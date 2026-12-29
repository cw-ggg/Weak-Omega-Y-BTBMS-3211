import R5SeriesFigureStep

/-! 任意有限序列的公开切割。给定目标外列数，把切割改排为从左向右的扫描。 -/
set_option autoImplicit false
set_option maxHeartbeats 220000
namespace R5Series.Figure

inductive Reach (K : ℕ) : Data → Prop
  | start (n : ℕ) : Reach K (seed K n)
  | pre {p : Data} {n : ℕ} (g : Reach K p) (l : 3 ≤ n) : Reach K (cut p n)
  | copy {p : Data} {j : ℕ} (g : Reach K p) (w : width p = j+1) (l : 3 ≤ j)
      (h : 0 < top p j) (n : ℕ) : Reach K (next p n)

def lower (N i : ℕ) (p : Data) : Data := cut (next (cut p (i+1)) (N-i)) N

inductive Script (K N : ℕ) : ℕ → Data → Prop
  | start (w : 3 ≤ N) : Script K N 3 (seed K (N-3))
  | advance {i : ℕ} {p : Data} (s : Script K N i p) (w : i < N) : Script K N (i+1) p
  | change {i : ℕ} {p : Data} (s : Script K N i p) (w : i < N) (h : 0 < top p i) :
      Script K N i (lower N i p)

variable {K N M n i j r m : ℕ} {p q : Data}

theorem Reach.good (a : Reach K p) : Good K p := by
  induction a with
  | start n => exact good_seed K n
  | pre _ l ih => exact ih.pre l
  | copy _ w l h n ih => exact (ih.release w l h n).good

theorem Good.project (g : Good K p) (l : 3 ≤ i) (w : i < width p) (a : 0 < top p i) (v : i < N) :
    width (lower N i p) = N ∧ cut (lower N i p) i = cut p i ∧ top (lower N i p) i < top p i := by
  have r := g.cut_release l w a (N-i)
  have u := g.earlier (by omega) w
  have z := r.long (by rw [top_cut p (Nat.lt_succ_self _)];exact u)
  unfold lower
  refine ⟨by rw [width_cut];omega,by rw [cut_cut _ v.le,r.pre,cut_cut _ (Nat.le_succ _)],?_⟩
  rw [top_cut _ v,← top_cut p (Nat.lt_succ_self _)]
  exact r.prior (by omega)

namespace Script

theorem valid (s : Script K N i p) : Reach K p ∧ width p = N ∧ 3 ≤ i ∧ i ≤ N := by
  induction s with
  | start w => exact ⟨.start _,by rw [width_seed];omega,le_rfl,w⟩
  | advance _ w ih => exact ⟨ih.1,ih.2.1,by have := ih.2.2.1;omega,w⟩
  | @change i p s w h ih =>
    obtain ⟨r,t,l,v⟩ := ih
    refine ⟨.pre (.copy (.pre r (by omega : 3 ≤ i+1)) (by rw [width_cut,t];omega) l ?_ (N-i))
      (by omega), (r.good.project l (w.trans_eq t.symm) h w).1, l, v⟩
    rw [top_cut _ (Nat.lt_succ_self _)];exact h

theorem project (s : Script K N i p) (v : i < N) (h : 0 < top p i) :
    cut (lower N i p) i = cut p i ∧ top (lower N i p) i < top p i :=
  (s.valid.1.good.project s.valid.2.2.1 (v.trans_eq s.valid.2.1.symm) h v).2

theorem rewind (s : Script K N i p) (l : 3 ≤ j) (w : j ≤ i) :
    ∃ q, Script K N j q ∧ cut q j = cut p j := by
  induction s with
  | start a =>
    obtain rfl : j = 3 := by omega
    exact ⟨_,.start a,rfl⟩
  | @advance i p s a ih =>
    rcases w.eq_or_lt with rfl|w
    · exact ⟨_,s.advance a,rfl⟩
    exact ih (by omega)
  | @change i p s a h ih =>
    obtain ⟨q,g,u⟩ := ih w
    exact ⟨q,g,u.trans (by rw [← cut_cut (lower N i p) w,(s.project a h).1,cut_cut _ w])⟩

theorem previous (s : Script K N (j+1) p) (l : 3 ≤ j) :
    ∃ q, Script K N j q ∧ cut q (j+1) = cut p (j+1) := by
  generalize e : j+1 = k at s
  induction s with
  | start w => omega
  | advance s _ => cases Nat.succ.inj e;exact ⟨_,s,rfl⟩
  | change s a h ih =>
    obtain ⟨q,f,u⟩ := ih e
    exact ⟨q,f,u.trans (s.project a h).1.symm⟩

theorem onward (s : Script K N i p) (l : i ≤ j) (h : j ≤ N) : Script K N j p := by
  induction j, l using Nat.le_induction with
  | base => exact s
  | succ n _ ih => exact (ih (by omega)).advance h

theorem project_word (g : Good K p) (b : Good K q) (w : 3 ≤ n) (h : width q = n)
    (l : q.1 <+: p.1) : cut p n = q := by
  apply (g.pre w).of_word b
  obtain ⟨s,v⟩ := l
  change p.1.take (n+2) = _
  rw [← v,← h,← b.len,List.take_append_of_le_length le_rfl,List.take_length]

theorem seed_prefix (K : ℕ) (l : n ≤ N) : (seed K n).1 <+: (seed K N).1 := by
  rw [raw_seed,raw_seed]
  exact OmegaY.Expansion.Dynamics.next_prefix (eight (K+1)).val l

theorem seed_pre (K : ℕ) (w : 3 ≤ n) (h : n ≤ N) :
    cut (seed K (N-3)) n = seed K (n-3) :=
  project_word (good_seed K _) (good_seed K _) w ((width_seed _ _).trans (Nat.add_sub_of_le w))
    (seed_prefix _ (Nat.sub_le_sub_right h _))

theorem contract (s : Script K N i p) (l : i ≤ n) (u : n ≤ N) : Script K n i (cut p n) := by
  induction s with
  | start w => rw [seed_pre K l u];exact .start l
  | advance s a ih => exact (ih (by omega)).advance l
  | @change i p s a h ih =>
    have b := s.valid.2.2.1
    have w := a.trans_eq s.valid.2.1.symm
    have y := s.valid.1.good
    rcases l.eq_or_lt with rfl|o
    · rw [(s.project a h).1];exact ih le_rfl
    have t : 0 < top (cut p n) i := by rw [top_cut p o];exact h
    have e : cut (lower N i p) n = lower n i (cut p n) := by
      have v := y.cut_release b w h (N-i)
      have k := y.cut_release b w h (n-i)
      have t : top (cut p (i+1)) i < i := by rw [top_cut _ (Nat.lt_succ_self _)];exact y.earlier (by omega) w
      rw [lower,lower,cut_cut _ u,cut_cut p o]
      exact (y.pre (by omega : 3 ≤ i+1)).next_cut v.good k.good (by omega)
        (by have := v.long t;omega) (by have := k.long t;omega)
    rw [e];exact (ih l).change o t

end Script

def Normal (K : ℕ) (p : Data) := ∀ N, width p ≤ N → ∃ q, Script K N (width p) q ∧ cut q (width p) = p

theorem Normal.pre (g : Good K p) (a : Normal K p) (l : 3 ≤ n) : Normal K (cut p n) := by
  rcases lt_or_ge n (width p) with o|o
  · intro N;rw [width_cut,min_eq_left o.le]
    intro h
    obtain ⟨b,s,e⟩ := a (max N (width p)) (le_max_right _ _)
    obtain ⟨c,r,f⟩ := s.rewind l o.le
    exact ⟨_,r.contract h (le_max_left _ _),by rw [cut_cut _ h,f,← e,cut_cut _ o.le]⟩
  rw [g.full o];exact a

theorem Normal.copy (g : Good K p) (a : Normal K p) (w : width p = j+1) (l : 3 ≤ j)
    (h : 0 < top p j) (n : ℕ) : Normal K (next p n) := by
  have t := g.release w l h n
  have d := g.earlier (by omega) (by omega : j < width p)
  cases n with
  | zero =>
    have b : width (next p 0) ≤ j := by rw [t.len];simp
    have e := t.pre
    rw [t.good.full b] at e
    rw [e];exact a.pre g l
  | succ n =>
    have b := t.long d
    intro N v
    obtain ⟨b',s,e⟩ := a N (by omega)
    rw [w] at s e
    obtain ⟨c,r,f⟩ := s.previous l
    have eq := f.trans e
    have topc : 0 < top c j := by rw [← top_cut _ (Nat.lt_succ_self _),eq];exact h
    refine ⟨_,(r.change (by omega) topc).onward (by omega) v,?_⟩
    have g' := g.release w l h (N-j)
    have f' := g.next_cut g'.good t.good t.good.wide
      (show width (next p (n+1)) ≤ width (next p (N-j)) by have := g'.long d;omega) le_rfl
    rw [lower,eq,cut_cut _ v,f',t.good.full le_rfl]

theorem Reach.normal (a : Reach K p) : Normal K p := by
  induction a with
  | start n =>
    intro N;rw [width_seed];intro h
    exact ⟨_,(Script.start (K:=K) (N:=N) (by omega)).onward (by omega) h,
      by rw [Script.seed_pre K (by omega) h,Nat.add_sub_cancel_left]⟩
  | pre g l ih => exact ih.pre g.good l
  | copy g w l h n ih => exact ih.copy g.good w l h n

theorem Reach.script (a : Reach K p) : Script K (width p) (width p) p := by
  obtain ⟨q,s,h⟩ := a.normal _ le_rfl
  rw [s.valid.1.good.full s.valid.2.1.le] at h
  exact h ▸ s

end R5Series.Figure
