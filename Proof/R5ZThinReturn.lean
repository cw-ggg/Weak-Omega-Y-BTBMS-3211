import R5ZThinRoot

/-! 跨切口返回。先用落点处完全相同的早段合成两个较短返回，再排除未到切口的返回。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Thin
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open Failure (Local)
open Letter (Relative)
variable {s t u : Expr} {A B : Table} {b d e r j L : ℕ}

theorem combine_return (v : A.Over 1 (d+L) j) (k : 0 < d) (l : 0 < L)
    (g : ∀ i, ¬A.Over 1 d i) (h : Local A (1+d)) (q : A.Slide A (1+d) L (1+d+1)) : False := by
  have prop : ∀ i, 1 ≤ i → i < j → A.Slide A (1+d) L (i+d+1) := by
    intro i m
    induction i,m using Nat.le_induction with
    | base => exact fun _ => q
    | succ i m ih =>
      intro t
      exact (Failure.factor_step (Nat.le_add_right 1 d) le_rfl (by omega : 1 < i+1)
        (v.prior.restrict t) (.refl _ _) (Agree.refl _ _).dom
        (by rw [Nat.succ_add i];exact ih (by omega)) k l (g _) (h le_rfl)).1
  have y := v.start
  have a : A.Slide A (1+d) L (j+d) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [Nat.succ_add i];exact prop i (by omega) (by omega)
  obtain ⟨B,p,m,b⟩ := v.failed
  rw [← Nat.add_assoc] at m b
  exact b.2 ((Failure.factor_step (Nat.le_add_right 1 d) le_rfl y p m b.1 a k l (g _) (h le_rfl)).2.match_col
    (Nat.lt_succ_self _) _)

def Early (A : Table) (e b : ℕ) := ∀ ⦃i⦄, 1 < i → i < e →
  ∃ g k, A g k i ∧ 1 ≤ k ∧ (b < k ∨ G < g)

theorem cuts_early (f : Footing A e b) (m : Early A e b) (a : b ≤ 1) (y : A.Over r d j)
    (l : 1 ≤ r) (t : r+d < e) (z : e ≤ j+d) : False := by
  have k := y.width
  have u := y.bound_end
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ e)
  obtain ⟨g,w,h,p,q⟩ := m (by omega : 1 < i) (by omega)
  obtain ⟨X,o,v,bad⟩ := y.failed
  have c := o.carry (by omega : i < j+1) h
  have w' := lt h
  rw [push_right (by omega : r ≤ i)] at c
  have lo := p.trans (pushMono r d).le_apply
  have hi := lt c
  have no : ¬A (g.map (push r d)) (push r d w) (i+d) := by
    intro s
    obtain ⟨eq,le⟩ := (f.fill hi le_rfl (bound s)).mp s
    rcases q with q|q
    · exact q.not_ge ((pushMono r d).le_apply.trans le)
    exact q.not_ge ((Failure.raised _ _ _).trans_eq eq)
  rcases z.eq_or_lt with eq|lt
  · obtain rfl := Nat.add_right_cancel eq
    obtain ⟨s,g,k,h,v',_⟩ := bad.1 hi c no
    have := ((f.fill h le_rfl (bound v')).mp v').2;omega
  exact no ((v lt).mp c)

theorem cuts_cross (f : Footing A e b) (m : Early A e b) (y : A.Over r d j)
    (l : 1 < r) (t : r < e) (z : e ≤ r+d) : False := by
  obtain ⟨g,w,h,p,q⟩ := m l t
  have v := (over_return y (lt h)).mp h
  obtain ⟨rfl,k⟩ := (f.fill ((lt h).trans t) z (bound v)).mp v
  exact (q.resolve_left k.not_gt).false

theorem assemble (f : Footing A e b) (m : Early A e b) (a : b ≤ 1) (l : 1 < e) (o : Ordered A)
    (v : Local (A.take e) 1) (z : Local A e) (g : ∀ i, ¬A.Over 1 (e-1) i) : Local A 1 := by
  intro r d j k y
  have t := y.start
  have u := y.bound_end
  rcases lt_or_ge r e with p|p
  case inr => exact z p y
  rcases lt_or_ge (r+d) e with c|c
  · rcases lt_or_ge (j+d) e with h|h
    · exact v k (y.change ((take_same _ _).restrict h))
    exact cuts_early f m a y k c h
  rcases k.eq_or_lt with rfl|k
  case inr => exact cuts_cross f m y k p c
  rcases c.eq_or_lt with rfl|c
  · rw [show 1+d-1 = d by omega] at g;exact g _ y
  have eq : 1+(e-1) = e := by omega
  let L := 1+d-e
  have h : d = e-1+L := by unfold L;omega
  rw [h] at y
  have pr : A.Return e (e+L) := by
    intro w i s
    have l' : e+L = 1+d := by unfold L;omega
    exact (f.fill s le_rfl (by omega)).trans (f.fill s (by omega) (by omega)).symm
  exact combine_return y (by omega) (by unfold L;omega) g (by rwa [eq]) (by rw [eq];exact Failure.start o pr)

theorem join_relative (v : Block s) (z : Shape u) (w : t.val = join s u b) (h : b ≤ 1)
    (k : b = 1 → Head s) : Relative t ↔ Relative s ∧ Relative u ∧ u.val < t.val := by
  have l := thin_length v.toThin
  have a := join_start v.toThin z w
  have y : b = 0 ∨ b = 1 ∧ Block s := by
    rcases h.eq_or_lt with rfl|q
    · exact .inr ⟨rfl,v⟩
    exact .inl (by omega)
  have f := join_slice v.toThin z w y
  have q := f.local_iff h a.attached
  have r : (∀ i, ¬(code t).Over 1 (len s-1) i) ↔ u.val < t.val := by
    have m := join_width z w
    have ne : u.val ≠ t.val := by intro e;unfold len at m l;rw [e] at m;omega
    rw [← not_le,le_iff_lt_or_eq,or_iff_left (Ne.symm ne)]
    rcases z with z|z
    · have e : len u = 1 := by rw [len,z];rfl
      have k : ¬ t.val < u.val := by
        obtain ⟨p,d⟩ := a.start;rw [d,z];simp
      refine ⟨fun _ => k,?_⟩
      intro _ i o
      have := o.start;have u := o.bound_end;rw [code_n] at u;omega
    rw [← root_fails v z w h,not_exists]
  refine ⟨fun t' => ⟨local_before w t',q.mp (fun ⦃_ _ _⦄ y => t' (l.le.trans y)),
    r.mp (fun _ => t' le_rfl)⟩,?_⟩
  rintro ⟨t',u',e⟩
  apply assemble f.toFooting _ h l (code_order _) (by rw [join_take w];exact t') (q.mpr u') (r.mpr e)
  intro i b' r'
  have m := join_pre w
  have r0 : i < (code s).n := by rwa [code_n]
  rcases y with rfl|⟨rfl,_⟩
  · exact ⟨G,1,(m r').mpr (v.link b' r0),le_rfl,.inl Nat.one_pos⟩
  obtain ⟨g,i',u,p,c⟩ := (k rfl).upper b' r0
  exact ⟨g,i',(m r').mpr u,p,c⟩

theorem block_relative (v : Head s) (z : Shape u) (w : t.val = join s u 1) :
    Relative t ↔ Relative s ∧ Relative u ∧ u.val < t.val := join_relative v.block z w le_rfl (fun _ => v)

theorem cons_relative (v : Block s) (z : Shape u) (w : t.val = join s u 0) :
    Relative t ↔ Relative s ∧ Relative u ∧ u.val < t.val := join_relative v z w Nat.one_pos.le (by simp)
end R5Z.Thin
