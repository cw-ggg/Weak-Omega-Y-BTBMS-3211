import R5ZSelfRankParents
/-! 末位 52 的生成性由最后一列的全部返回检验决定。 -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
namespace R5ZSelfRank
open OmegaY.Normalization.Scale Machine Table
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr next)
open R5Z.LetterRun R5Z.StrongRun
open R5ZSelfWriteY (Valid represent)
open R5ZFullWriteY (digits_eq)

def highGrid : Grid := grid.take 8 ++ [((grid[7]?).getD []) ++ [some (bare 7 1)]]

theorem highCert : Valid highGrid := by unfold Valid;decide +kernel
theorem highDigits : R5Z.LetterRun.decode highGrid = up := by rw [digits_eq];decide +kernel

def P := (restore highGrid).cols

theorem early : ∀ i ∈ List.range 8, P i = M i := by decide +kernel

theorem obstruction : ∀ i ∈ List.range 7, 0 < i →
    ¬ (∀ j ∈ List.range 8, i < j → same (predicted P (a i) (i - a i) j) (P j) j) := by
  unfold same;decide +kernel

theorem hit : same (predicted P 5 2 8) (P 8) 8 := by unfold same;decide +kernel


theorem regular {A : Table} (w : A.n = 9) (o : Ordered A) (v : Shows A P 9) : Regular A := by
  have s : Same (code src.val) A 8 := by
    intro k i j l
    have z := v (show j < 9 by omega)
    rw [early j (List.mem_range.mpr l)] at z
    exact (shown (show j < 9 by omega)).mem.symm.trans z.mem
  by_contra h
  obtain ⟨r,m,t,b⟩ := not_regular h
  obtain ⟨G,K,u⟩ := b.controller o
  have g := b.bad.start
  have f := b.bad.bound_end
  have l := u.peak.left
  have z : t - (m-r) + (m-r) = t := by omega
  have y := b.bad.period
  have endAt : t = 8 := by
    by_contra! j
    exact (return_iff src.val).mpr src.property (y.change (s.restrict (by omega)))
  subst t
  have k : r = a m := by
    rw [←returning m (by omega) (by omega)]
    exact (rise_index (u.change (s.restrict (by omega)) (by rw [←table.len];exact g.trans (by decide)))
      (shown.restrict (by omega)) (shown (by omega))).symm
  subst r
  obtain ⟨B,slide,pre,d⟩ := y.failed
  rw [z] at pre d
  have predictedAt (i : ℕ) (p : m < i) (q : i ≤ 8) :
      Reads B i (predicted P (a m) (m-a m) i) :=
    predicted_ok v (j:=i-(m-a m)) (by omega) (by omega) (slide.restrict (by omega))
      (pre.restrict q) (by omega) (by omega)
  rcases (Nat.le_of_lt_succ g).eq_or_lt with e|e
  · subst m
    have i := predictedAt 8 (by decide) le_rfl
    exact d.2 ((agree_iff i (v (by decide : 8 < 9))).mp ((same_iff i (v (by decide))).mp hit))
  apply obstruction m (List.mem_range.mpr e) (by omega)
  intro j a b
  have r := List.mem_range.mp a
  have i := predictedAt j b r.le
  have q := v (show j < 9 by omega)
  exact (same_iff i q).mpr ((agree_iff i q).mpr (pre.match_col r _))

theorem parent : ∃ s : GeneratedExpr, s.val.val = up ∧ OmegaY.PTO.child s 1 = src := by
  obtain ⟨x,e,_,_,g⟩ := represent highCert
  have v := restore_records (quickInput_ok x)
  rw [g] at v
  have k : (code x).n = 9 := v.len.symm
  have h := v.shows
  rw [k] at h
  have f := e.trans highDigits
  exact ⟨⟨x,(return_iff x).mp (regular k (code_order _) h)⟩,f,Subtype.ext (native_one f)⟩

theorem unique : ∃! p : GeneratedExpr × ℕ,
    len p.1.val ≤ 9 ∧ OmegaY.PTO.child p.1 p.2 = src := by
  obtain ⟨s,e,h⟩ := parent
  refine ⟨(s,1),⟨by change s.val.val.length ≤ 9;rw [e];decide,h⟩,?_⟩
  rintro ⟨t,n⟩ ⟨b,g⟩
  have u : (next t.val n).val = R5ZSelfReadY.original :=
    (congrArg (fun q : GeneratedExpr => q.val.val) g).trans left
  obtain ⟨l,rfl⟩ := (minimal b).mp u
  exact Prod.ext (Subtype.ext (Subtype.ext (l.trans e.symm))) rfl
end R5ZSelfRank
