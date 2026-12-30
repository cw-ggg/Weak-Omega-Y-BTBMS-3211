import R5SeriesFigureArchPeakLimit

/-! 闭段代换严格保序，后继提供下一个可重复区间。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series.Figure.Gate.Arch
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Level (Slice)
open Grid (Trace Roll Stamp dbl)
open Layer (Points After)
open Nest (Level Bridge Matched)
open Fall (Step Mark four)
open OneY.Normalization (push)
variable {K j r i n a d e h : ℕ} {v y u w : GeneratedExpr} {z x t b : Cut}
  {A B C D : Table} {p q s : Data}

theorem bump_le (d0 : Short K p) (d1 : Short K q) (l : p.2 < q.2) : (bump p).2 ≤ q.2 := by
  obtain ⟨_,_,rfl,d0⟩ := Zero.real d0
  obtain ⟨_,_,rfl,_⟩ := Zero.real d1
  obtain ⟨_,_,e,_⟩ := Zero.real d0.bump
  rw [e];exact le_of_not_gt fun h => (Order.succ_le_iff.mpr ((Nest.rank_lt _ _).mpr l)).not_gt
    (((Nest.rank_lt _ _).mpr h).trans_eq (Zero.bump_rank e))

theorem unit_le (f : Short K q) : (unit K).2 ≤ q.2 := by
  obtain ⟨_,e,g⟩ := unit_value K
  obtain ⟨_,_,rfl,v0⟩ := Zero.real f
  rw [e];apply le_of_not_gt;intro h
  have k := ((Nest.rank_lt _ _).mpr h).trans_eq g
  rw [← zero_add (1 : Ordinal.{0}),← Order.succ_eq_add_one] at k
  exact (Order.succ_le_iff.mpr v0.1.info.1).not_gt k

theorem mono_word (s : Data) (m : Short K p) (n : Short K q) (l : p.2 < q.2) :
    (roof s p).1 < (roof s q).1 := by
  have g := (m.1.lt n.1).mpr l
  have h : List.Lex (fun a b : ℕ => a < b) (p.1.drop 2) (q.1.drop 2) := by
    have k := (List.lt_iff_lex_lt _ _).mp g
    have e0 : [1,K+4] ++ p.1.drop 2 = p.1 := by rw [← (Zero.lower m).2.2.1,List.take_append_drop]
    have e1 : [1,K+4] ++ q.1.drop 2 = q.1 := by rw [← (Zero.lower n).2.2.1,List.take_append_drop]
    rw [← e0,← e1,List.cons_append,List.cons_append,List.nil_append,List.cons_append,List.cons_append,
      List.nil_append,List.lex_cons_iff,List.lex_cons_iff] at k;exact k
  apply (List.lt_iff_lex_lt _ _).mpr
  apply List.Lex.append_left
  have aux {a b : List ℕ} (z : List.Lex (fun a b : ℕ => a < b) a b) :
      List.Lex (fun a b : ℕ => a < b) (a.map (· + 3)) (b.map (· + 3)) := by
    induction z with
    | nil => exact .nil
    | rel l => exact .rel (Nat.add_lt_add_right l _)
    | cons _ ih => exact .cons ih
  exact aux h

theorem mono (h : Holds K s p) (f : Holds K s q) : (roof s p).2 < (roof s q).2 ↔ p.2 < q.2 := by
  rw [← lt h.matched.rank f.matched.rank]
  refine ⟨fun u => lt_of_not_ge (fun k => ?_),mono_word _ h.cap f.cap⟩
  rcases k.eq_or_lt with e|e
  · have v0 : q = p := Prod.ext ((f.cap.1.equal h.cap.1).mpr e) e;rw [v0] at u;exact lt_irrefl _ u
  exact u.not_gt (mono_word _ f.cap h.cap e)

theorem roof_unit (s : Data) (K : ℕ) : roof s (unit K) = Wave.peak s := by
  apply Prod.ext
  · simp [roof,four,unit,Wave.peak]
  have h : (four s).2.cols.length = width s+1 := by rw [four,BTBMS.Tree.cols,List.length_append,Nest.Floor.wide];rfl
  rw [roof,placeB,List.take_of_length_le h.le]
  simp only [unit,four,Wave.peak,BTBMS.Scan.shift,BTBMS.Tree.map,BTBMS.Tree.cols,BTBMS.Tree.mapCols,
    BTBMS.Tree.mapCol,List.map_cons,List.map_nil,fill,if_true,List.append_assoc,Nest.Floor.wide];rfl

theorem above (s : Data) (d0 : Short K q) : (roof s q).1 < (peak s).1 := by
  have m := (Zero.lower d0).1
  have h : q.1.drop 2 = 2 :: q.1.drop (2+1) := by
    have k := (Zero.lower d0).2.1;rw [Affine.num,List.getElem?_eq_getElem m,Option.getD_some] at k
    rw [List.drop_eq_getElem_cons m,k]
  rw [roof,four,List.append_assoc,peak,h,List.map_cons]
  exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (.cons (.rel (by decide : 5 < 6))) _)

theorem lower (b : Holds K s q) : s.2 < (roof s q).2 := by
  apply (lt b.before.matched.1.rank b.matched.rank).mp
  rw [roof,four,List.append_assoc]
  exact (List.lt_iff_lex_lt _ _).mpr (by simpa only [List.append_nil] using
    (List.Lex.append_left (fun a b : ℕ => a < b) (t₁:=[]) (t₂:=[4] ++ (q.1.drop 2).map (· + 3)) .nil s.1))

end R5Series.Figure.Gate.Arch
