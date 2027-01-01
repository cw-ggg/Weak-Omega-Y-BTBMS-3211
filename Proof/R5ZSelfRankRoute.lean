import R5ZSelfRankCuts
/-! 正向验证一次复制。用输出的首段识别降峰，再逐列归纳。 -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace R5ZSelfRank
open OmegaY.Normalization.Scale Table Machine OmegaY.Expansion Dynamics
open R5Z.LetterRun R5Z.StrongRun
open R5ZSelfWriteY (Valid represent)
open R5ZFullWriteY (digits_eq)
open OmegaY.PTO (child rho)

theorem single {s t : Expr} {N : Mat} {u : List ℕ} {k m a : ℕ}
    (h : s.val = u ++ [k+1]) (l : 0 < k) (f : t.val.take (u.length+1) = u ++ [k])
    (w : len t = m) (v : Shows (code t) N m) (r : anchor N u.length = a)
    (b : m = u.length + (u.length-a))
    (test : ∀ j ∈ List.range m, u.length < j → same (predicted N a (u.length-a) j) (N j) j) :
    next s 1 = t := by
  obtain ⟨K,y,p,e⟩ := lower_code h (Nat.succ_lt_succ l)
    (t:=Dynamics.take t (u.length+1)) f
  rw [code_take] at e
  have z : Same p.down (code t) (u.length+1) := e ▸ take_same _ _
  have c : u.length < m := by
    have q := congrArg List.length f
    simp [show t.val.length = m from w] at q;omega
  have a' : anchor N u.length = y := up_index p (code_order _)
    (v.change (p.down_same.symm.trans (z.restrict (Nat.le_succ _))) c.le le_rfl)
    ((v c).change z (Nat.lt_succ_self _))
  obtain rfl := r.symm.trans a'
  obtain ⟨B,size,_,tiles,eq⟩ := actual (s:=s) (x:=u.length) (by simp [len,h]) p 1
  have cut : border u.length a 1 = m := by simp [border,b]
  have slide := tiles.period p.left (show 0 < 1 by decide) (show 0+1 ≤ 1 by decide)
  rw [Nat.one_mul] at slide
  have con (j : ℕ) (lo : u.length < j) (hi : j ≤ m) : Same B (code t) j := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases (Nat.le_of_lt_succ lo).eq_or_lt with g|g
      · rw [←g];exact tiles.start.trans z
      have d := ih g (by omega)
      have q := p.left
      have u' := slide.restrict (show j-(u.length-a)+1 ≤ border u.length a 0 + 1 by unfold border;omega)
      have o := predicted_ok v (j:=j-(u.length-a)) (a:=a) (by omega)
        (show j = j-(u.length-a)+(u.length-a) by omega)
        (u'.source (d.symm.restrict (by omega))) d (by omega) (by omega)
      have t' := v (show j < m by omega)
      exact d.column ((agree_iff o t').mp ((same_iff o t').mp (test _ (List.mem_range.mpr hi) g)))
  apply code_injective
  rw [eq,cut]
  exact take_eq (con m c le_rfl) (by omega) (by rw [code_n,w])

def five : Grid := grid.take 4 ++ [[some (bare 0 1),none,none,none]]

theorem start : ∃ s : GeneratedExpr, s.val.val = [1,3,10,11,3] := by
  have c : Valid five := by unfold Valid;decide +kernel
  obtain ⟨s,h,_,_,z⟩ := represent c
  have e : s.val = [1,3,10,11,3] := by rw [h,digits_eq];decide +kernel
  have q := restore_records (quickInput_ok s)
  rw [z] at q
  have w : (code s).n = 5 := q.len.symm
  have u := q.shows
  rw [w] at u
  have r : (code s).Regular := by
    by_contra l
    obtain ⟨a,m,t,b⟩ := not_regular l
    obtain ⟨G,K,f⟩ := b.controller (code_order _)
    have d := b.bad.bound_end
    have k := b.bad.start
    have old : Same (code src.val) (code s) 4 := by
      intro K i j l
      have p : ∀ x ∈ List.range 4, (restore five).cols x = M x := by decide +kernel
      have q := u (show j < 5 by omega)
      rw [p _ (List.mem_range.mpr l)] at q
      exact (shown (by omega : j < 9)).mem.symm.trans q.mem
    have endAt : t = 4 := by
      by_contra! n
      exact (return_iff src.val).mpr src.property (b.bad.period.change (old.restrict (by omega)))
    subst t
    have y := f.peak.left
    have ai : anchor (restore five).cols m = R5ZSelfRank.a m := by
      rw [←returning m (by omega) (by omega)]
      exact (rise_index f (u.restrict (by omega)) (u (by omega))).trans
        (rise_index (f.change (old.restrict (by omega)) (by rw [←table.len];exact k.trans (by decide)))
          (shown.restrict (by omega)) (shown (by omega))).symm
    have i := (accepts_iff u (show 4 < 5 by decide) k f).mpr b.bad
    rw [accepts,period,ai] at i
    let N := (restore five).cols
    have n : ∀ j ∈ List.range 4, 0 < j →
        (∀ x ∈ List.range 4, j < x → same (predicted N (R5ZSelfRank.a j) (j-R5ZSelfRank.a j) x) (N x) x) →
        (∀ p ∈ N 4, p.2 < 3) ∧ (bare 3 1,3) ∈ predicted N (R5ZSelfRank.a j) (j-R5ZSelfRank.a j) 4 ∧
        (bare 3 1,3) ∉ N 4 := by
      unfold same;decide +kernel
    apply i.2.2.2
    suffices f : ∀ x ∈ List.range 4, m < x → same (predicted N (R5ZSelfRank.a m) (m-R5ZSelfRank.a m) x) (N x) x by
      obtain ⟨g,b,c⟩ := n _ (List.mem_range.mpr k) i.1 f
      exact fun p h _ _ => ⟨_,b,g p h,by decide,c⟩
    intro x hx h
    have r := List.mem_range.mp hx
    have g := b.bad.period
    obtain ⟨B,slide,pre,_⟩ := g.failed
    have ad : R5ZSelfRank.a m = a := ai.symm.trans (rise_index f (u.restrict (by omega)) (u (by omega)))
    rw [ad]
    have o := predicted_ok u (a:=a) (j:=x-(m-a)) (show a < x-(m-a) by omega)
      (show x = x-(m-a)+(m-a) by omega) (slide.restrict (by omega)) (pre.restrict (by omega)) (by omega) (by omega)
    exact (same_iff o (u (by omega))).mpr ((agree_iff o (u (by omega))).mpr (pre.match_col (by omega) _))
  exact ⟨⟨s,(return_iff _).mp r⟩,e⟩

def grid26 : Grid := grid.take 7 ++ [((grid[4]?).getD []) ++ List.replicate 3 (some (bare 4 0))]
def grid25 : Grid := grid.take 7 ++ [((grid[6]?).getD []) ++ [some (bare 0 0)]]
def mid (n : ℕ) := [1,3,10,11,2,5,15,n]

noncomputable def root := start.choose
noncomputable def middle := child root 1
noncomputable def near := child middle 1

theorem rootWord : root.val.val = [1,3,10,11,3] := start.choose_spec

theorem middleWord : middle.val.val = mid 26 := by
  have c : Valid grid26 := by unfold Valid;decide +kernel
  obtain ⟨s,h,_,_,z⟩ := represent c
  have e : s.val = mid 26 := by rw [h,digits_eq];decide +kernel
  have q := restore_records (quickInput_ok s)
  rw [z] at q
  have w : (code s).n = 8 := q.len.symm
  have v := q.shows
  rw [w] at v
  have a : anchor (restore grid26).cols 4 = 0 := by
    have b : ∀ j ∈ List.range 4, 0 < j → ¬ same ((restore grid26).cols j) ((restore grid26).cols 4) j := by
      unfold same;decide +kernel
    apply OneY.Normalization.Machine.last_eq (by decide : 0 < 4)
    · exact (same_iff (v (by decide : 0 < 8)) (v (by decide : 4 < 8))).mp (by unfold same;decide +kernel)
    exact fun j l u g => b _ (List.mem_range.mpr u) l
      ((same_iff (v (by omega)) (v (by decide : 4 < 8))).mpr g)
  have d := single (s:=root.val) (u:=[1,3,10,11]) (k:=2) rootWord (by decide)
    (t:=s) (by rw [e];rfl) (by rw [←code_n,w]) v a (by decide) (by unfold same;decide +kernel)
  exact (congrArg Subtype.val d).trans e

theorem nearWord : near.val.val = mid 25 := by
  have c : Valid grid25 := by unfold Valid;decide +kernel
  obtain ⟨s,h,_,_,z⟩ := represent c
  have e : s.val = mid 25 := by rw [h,digits_eq];decide +kernel
  have q := restore_records (quickInput_ok s)
  rw [z] at q
  have w : (code s).n = 8 := q.len.symm
  have v := q.shows
  rw [w] at v
  have a : anchor (restore grid25).cols 7 = 6 := by
    apply OneY.Normalization.Machine.last_eq (by decide : 6 < 7)
    · exact (same_iff (v (by decide : 6 < 8)) (v (by decide : 7 < 8))).mp (by unfold same;decide +kernel)
    intro i l u;omega
  have d := unit_step (s:=middle.val) (u:=[1,3,10,11,2,5,15]) (k:=25) middleWord e (by decide) v
    (by change anchor (restore grid25).cols 7 + 1 = 7;rw [a])
  exact (congrArg Subtype.val d).trans e

theorem nearOne : child near 1 = above := by
  have c : Shows (code above.val) P 9 := by
    obtain ⟨s,h,_,_,z⟩ := represent highCert
    have e : s = above.val := Subtype.ext ((h.trans highDigits).trans aboveWord.symm)
    have q := restore_records (quickInput_ok s)
    rw [z,e] at q
    have w : (code above.val).n = 9 := q.len.symm
    have v := q.shows;rw [w] at v;exact v
  have a : anchor P 7 = 5 := by
    apply OneY.Normalization.Machine.last_eq (by decide : 5 < 7)
    · exact (same_iff (c (by decide : 5 < 9)) (c (by decide : 7 < 9))).mp (by unfold same;decide +kernel)
    intro i l u g
    obtain rfl : i = 6 := by omega
    exact (by unfold same;decide +kernel : ¬same (P 6) (P 7) 6)
      ((same_iff (c (by decide : 6 < 9)) (c (by decide : 7 < 9))).mpr g)
  exact Subtype.ext (single (s:=near.val) (u:=[1,3,10,11,2,5,15]) (k:=24) nearWord
    (by decide) (t:=above.val) (by rw [aboveWord];rfl) (by rw [len,aboveWord];rfl) c a
    (by decide) (by unfold same;decide +kernel))

theorem address : child (child (child (child root 1) 1) 1) 1 = src := by
  change child (child near 1) 1 = _;rw [nearOne,sourceOne]
end R5ZSelfRank
