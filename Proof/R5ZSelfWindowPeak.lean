import R5ZSelfWindowSlots
/-! 相邻普通支之间可反复插入双裸头和其单裸子列，给出实物地址的严格下界。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZSelfWindow
open R5ZSelfRank (dst Local shortBound)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5Global.Layers
open R5Series.Figure (raw Data)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (child)
open Ordinal
open scoped Ordinal
noncomputable section

def insert (n j : ℕ) : Data := Nat.rec (motive:=fun _ => Data) (raw (read n) (line n))
    (fun _ p => ELimit.peak p) j

theorem insertStep (n j : ℕ) : insert n (j+1) = ELimit.peak (insert n j) := rfl

theorem insertWord (n j : ℕ) : (insert n j).1 = (read n).val.val ++ (List.replicate j [4,5]).flatten := by
  induction j with
  | zero => simp [insert,raw]
  | succ j ih =>
    change (insert n j).1 ++ [4,5] = _
    rw [ih,List.replicate_succ',List.flatten_append,List.append_assoc];rfl

theorem placed (n j : ℕ) : ∃ s x, insert n j = raw s x ∧ Local x s ∧
    Eps.Limit (R x) ∧ R (line n) ≤ R x ∧ R x < R (line (n+1)) := by
  induction j with
  | zero => exact ⟨_,_,rfl,localRead n,(doubleLine n).1,le_rfl,increasing (Nat.lt_succ_self n)⟩
  | succ j ih =>
    obtain ⟨s,x,e,h,l,g,q⟩ := ih
    have a : Eps.At 0 (insert n j) (R x) := ⟨_,_,e,h,rfl,.inr l.2.1⟩
    have b := q.trans ((below _).trans shortBound)
    obtain ⟨t,y,v,m,r,_⟩ := (ELimit.reached a (.inr l) b).1
    rw [insertStep]
    refine ⟨_,_,v,m,?_,?_,?_⟩
    · rw [r];exact Eps.limit _
    · rw [r];exact g.trans (Eps.gt _).le
    rw [r];exact (doubleLine _).2 _ q

theorem gap (n j : ℕ) : (read n).val.val ++ (List.replicate j [4,5]).flatten < (read (n+1)).val.val := by
  obtain ⟨s,x,e,h,_,_,q⟩ := placed n j
  rw [←insertWord,e]
  exact (h.1.1.lt (localRead _).1.1).mpr ((R5TriProbe.compare _ _).mp q)

theorem limits {s : GeneratedExpr} (a : Local dst s) :
    (∃ k w, s.val.val = start ++ k :: w ∧ 4 ≤ k ∧ k ≤ 51) ∧
    (∀ n j, (read n).val.val ++ (List.replicate j [4,5]).flatten < s.val.val) ∧
    (∀ j, start ++ (List.replicate j [4,5]).flatten < s.val.val) := by
  have f (n j : ℕ) := (gap n j).trans (show (read (n+1)).val.val < s.val.val from
    ((localRead _).1.1.lt a.1.1).mpr ((R5TriProbe.compare _ _).mp (below _)))
  refine ⟨digits a splitHere doubleDst.1.2.1,f,?_⟩
  rw [←readZero];exact f 0

theorem rise (n j : ℕ) : ∃ s x, insert n (j+1) = raw s x ∧ Local x s ∧
    (∀ k, (OmegaY.PTO.child s k).val.val = (insert n j).1 ++ List.replicate (k+1) 4 ∧
      (R5PointAnchor.code (child x k)).columns = R5Series.Figure.cols (insert n j) ++
        List.replicate (k+1) R5PointAnchor.duo) := by
  obtain ⟨v,y,e,h,l,_,q⟩ := placed n j
  have a : Eps.At 0 (insert n j) (R y) := ⟨_,_,e,h,rfl,.inr l.2.1⟩
  obtain ⟨s,x,w,m,_⟩ := placed n (j+1)
  refine ⟨_,_,w,m,fun k => ?_⟩
  have b := q.trans ((below _).trans shortBound)
  have r := (ELimit.children a (ELimit.below b).le w).2.2.2 k
  have i := Eps.tower_y (insert n j) (k+1)
  have z := Eps.tower_b (insert n j) (k+1)
  rw [r] at i z;exact ⟨i,z⟩
end
end R5ZSelfWindow
