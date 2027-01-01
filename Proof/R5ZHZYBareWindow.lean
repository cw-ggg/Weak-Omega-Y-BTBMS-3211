import R5ZHZYBarePhysical
/-! 只比较两个明确边界之间的标准森林。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZHZYBare
open R5ZFullPairRank (array stripe dst y)
open R5PointAnchor (child)
open R5TriProbe (R compare)
open R5WReselectReview (Cut)
open R5ZFan (leaf lowRoot rootBT)
open R5Z.Phys (board_lt board tokens)
open Ordinal
noncomputable section

def T (n : ℕ) := child (A (n+1)) 2

theorem tower_leaf (n m : ℕ) : leaf (tower n (m+1)) := by
  have low : lowRoot ∉ (List.range n).map (stripe 0 0) := by
    intro h
    obtain ⟨j,_,e⟩ := List.mem_map.mp h
    simp [stripe,R5ZFullPairRank.pair,lowRoot,BTBMS.Tree.empty] at e
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [R5Global.Level.RawClean,R4Validity.columns,tower,tip,array,BTBMS.Tree.cols,BTBMS.Tree.cols]
    simp [R4Validity.col_nil,stripe]
    exact fun h => List.cons_ne_nil _ _ ((R4Validity.col_nil _).mp h.symm)
  · simp only [tower,tip,array,BTBMS.Tree.cols,List.cons_append,List.mem_cons,List.mem_append,
      low,false_or]
    simp [lowRoot,stack_succ,BTBMS.Tree.empty]
  simp [tower,tip,array,BTBMS.Tree.cols,rootBT]

theorem fixed_T (n : ℕ) : ω ^ R (T n) = R (T n) := by
  apply (R5ZFan.leaf_iff _).mp
  rw [T,expand_stack];exact tower_leaf n 1

theorem left (n : ℕ) : R (A n) < R (Q n) := by
  rw [R5TriProbe.compare,rawA,rawQ,middle,tip,array,BTBMS.Tree.cols,board_lt,board,board,List.map_append]
  generalize List.map tokens ([] :: (List.range n).map (stripe 0 0)) = p
  conv => lhs;rw [←List.append_nil p]
  exact prepend_lt _ (List.nil_lt_cons ..)

theorem right (n : ℕ) : R (T n) < R (A (n+1)) := (gap n).2

theorem separated (n : ℕ) : R (T n) < R (Q (n+1)) := (right n).trans (left _)

def Band (n : ℕ) := {x : Cut // middle n ≤ x.val.val ∧ x.val.val < tower n 2}

theorem inside {x : Cut} {n : ℕ} :
    (middle n ≤ x.val.val ∧ x.val.val < tower n 2) ↔ (R (Q n) ≤ R x ∧ R x < R (T n)) := by
  rw [←not_lt,←not_lt (a:=R x),R5TriProbe.compare,R5TriProbe.compare,rawQ,T,expand_stack]

theorem physical {n : ℕ} (x : Band n) : R5ZHZYPhys.P 1 0 x.val.val.val := by
  apply before x.val.val.property
  rw [←R5ZFullPairRank.raw,←R5TriProbe.compare]
  exact ((inside.mp x.property).2.trans (right n)).trans
    (R5PointAnchor.smaller (R5ZFullPairRank.live 0 false).ne _)

theorem band_bound {n : ℕ} {β : Ordinal.{0}} (f : Band n → Ordinal.{0})
    (mono : ∀ x z, R x.val < R z.val → f x < f z) (bounded : ∀ x, f x < β) :
    R (T n) ≤ R (Q n) + β := by
  have each (x : Band n) : R x.val ≤ R (Q n) + f x := by
    induction x using (InvImage.wf (fun z : Band n => R z.val) wellFounded_lt).induction with
    | h x ih =>
      apply le_of_not_gt
      intro l
      obtain ⟨z,e⟩ := R5Series.lowerAt l
      have lt := e.trans_lt l
      let v : Band n := ⟨z,inside.mpr ⟨by rw [e];exact self_le_add_right _ _,
        lt.trans (inside.mp x.property).2⟩⟩
      exact (ih v lt).not_gt ((add_lt_add_right (mono v x lt) _).trans_eq e.symm)
  apply le_of_not_gt
  intro l
  obtain ⟨x,e⟩ := R5Series.lowerAt l
  let v : Band n := ⟨x,inside.mpr ⟨by rw [e];exact self_le_add_right _ _,e.trans_lt l⟩⟩
  exact (each v).not_gt ((add_lt_add_right (bounded v) _).trans_eq e.symm)
end
end R5ZHZYBare
