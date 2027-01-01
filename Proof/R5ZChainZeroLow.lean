import R5ZChainZeroGrand
import R5ZChainZeroPaths

/-! 免付的低窗。约去冠以后低于 [1,2,5,8,10] 的局部权严格小于 A。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZChain.HZY.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open TBMS.Native (Expr Column)
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open Ordinal
open Segment Payment
noncomputable section
variable {T V : Table} {a x g j i n : ℕ} {s : List ℕ} {b : Expr} {z t y : Cut}

open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
local notation "B" => R5Series.board
variable {u v : State} {w : GeneratedExpr}

local notation "ch" => OmegaY.PTO.child


open OmegaY.Normalization R5Z.Letter
open scoped Ordinal

theorem low (m : R5Global.Atom w.val.val) (h : w.val.val[4]? = some 2)
    (f : 1 :: w.val.val.drop 4 < [1,2,5,8,10]) : wt 4 (B w) < R A := by
  obtain ⟨v,y,d⟩ := anchor
  have u : R5Global.Atom (R5Z.Roots.raw v) := by rw [R5Z.Roots.raw,y,R5Global.Atom];decide
  obtain ⟨t,e,r,k,g⟩ := R5Z.Roots.excise u (by decide : 0 < 3) (by rw [len,y];decide)
    (fun l => by
      have q : v.val.val[3]? = some 2 := by rw [y];rfl
      rw [List.getElem?_eq_getElem l] at q;exact Option.some.inj q)
  rw [R5Z.Roots.raw,y] at e
  change t.val = [1,2,5,8,10] at e
  have j : Strong t := by
    refine ⟨⟨⟨[5,8,10],e⟩,by rw [e];decide⟩,by rw [len,e];decide,?_⟩
    intro i a b;rw [len,e] at b
    have l : i = 2 ∨ i = 3 ∨ i = 4 := by simp at b;omega
    simp only [e];rcases l with rfl|rfl|rfl <;> simp
  have p : rank t ≤ R A := by
    have c := (isNormal_opow one_lt_omega0).strictMono.injective (r.power.symm.trans j.fixed.symm)
    rw [← c,g,← d.equal,← core];exact local_le _ _
  have l : 4 < len w.val := List.getElem?_eq_some_iff.mp h |>.choose
  rw [List.getElem?_eq_getElem l] at h
  obtain ⟨s,b,i,o,q⟩ := R5Z.Roots.excise (x:=w) m (by decide : 0 < 4) l.le
    (fun _ => Option.some.inj h)
  have c : Thin s := i.resolve_left (by rw [b,R5Z.Roots.raw,List.drop_eq_getElem_cons l];simp;exact l)
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le ((rank_iff c o j.toThin k).mpr ?_) p)
  · rw [i.power,q];exact (isNormal_opow one_lt_omega0).strictMono.le_apply
  change Earlier s.val t.val
  rw [b,e];exact f

def Paid (T : Table) := ∃ w : GeneratedExpr, T = B w ∧ R5Global.Atom w.val.val ∧
  w.val.val[4]? = some 2 ∧ 1 :: w.val.val.drop 4 < [1,2,5,8,10]

theorem Paid.close (r : Paid T) (p : Frame 1 T (code z)) : wt 4 T < R z := by
  obtain ⟨w,rfl,m,h,f⟩ := r
  exact ((low m h f).trans order.1).trans_le (lower (x:=child C 1) p.2.2)

theorem small : Paid (B (ch (arm 0) 0)) := by
  have e : (ch (arm 0) 0).val.val = [1,3,8,9,2,5] := by
    have v : (ch (arm 0) 0).val = OmegaY.Expansion.Dynamics.take (branch 0 0).val 6 := by
      apply code_injective
      rw [code_take,← R5Series.board,R5Series.native _ (by rw [arm_size]) (tip 0),term_zero,arm,
        R5Series.native _ root.1 root.2,term_zero,take_take _ (by decide)];rfl
    rw [v];change (branch 0 0).val.val.take 6 = _;rw [zero_words.1];rfl
  exact ⟨_,rfl,by rw [e,R5Global.Atom];decide,by rw [e];decide,by rw [e];decide⟩
end
end R5ZChain.HZY.Zero
