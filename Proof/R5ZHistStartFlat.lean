import R5ZHistStartCrown
/-! 整棵界对着匹配冠的高段，可删去右边的所有低树。 -/
set_option autoImplicit false
namespace R5Z.HistStart
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}

theorem high_prefix (x : ℕ) (s : List Key) (R : Stack) :
    top x s R <+: (PhysBT.body x R).cols := by
  obtain ⟨T,f⟩ := show top x s R <+: R from (read_high x (x+1) s R).1
  rw [PhysBT.body,Tree.cols]
  conv_rhs => rw [← f,List.takeWhile_append_of_pos (high_below (scanned _ _ _))]
  exact List.prefix_append _ _

theorem cut_raw (ear : Earlier x b) (n : Noninc (tokens (priceRow x b))) (k : KeyOK x s)
    (rows : Rows (x+1) D) (lay : D.cols = P ++ crown x b s P :: R) (bound : forest (top (x+1+P.length) s R) ≤ shift x (1+P.length) D) :
    forest (top (x+1+P.length) s R) ≤ shift x (1+P.length) (forest P) := by
  let d := 1+P.length
  let y := x+1+P.length
  let W := top y s R
  have band : Band y s W := by
    intro B a T e
    obtain ⟨U,u⟩ := show W <+: R from (read_high y (y+1) s R).1
    rw [e,List.append_assoc,List.cons_append] at u
    rw [← u,← List.singleton_append,← List.append_assoc,← List.append_assoc] at lay
    have r := (row_at rows lay).2
    rw [show x+1+(P ++ [crown x b s P] ++ B).length = y+1+B.length by simp [y];omega] at r
    exact high_iff.mpr ⟨r,scanned y s R _ _ _ e⟩
  have sub : forest W ≤ shift x d D := bound
  by_contra! gt
  have act : UndoAt y s (shift x d D) (forest W) := by
    refine ⟨P.map (move x d),W,(crown x b s P::R).map (move x d),[],?_,by simp,?_,band _,?_⟩
    · rw [← List.map_append,← lay,← Phys.shift_cols,unpack]
    · rw [← Phys.shift_cols];exact gt
    intro a T e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    have u := under_shift d (by omega : x ≤ x+1+P.length) k.2.2 (crown_below ear n k.2.2 k.1 P)
    rw [List.length_map,show y=x+d by unfold y d;omega,show x+d+1+P.length=x+1+P.length+d by omega]
    exact u
  exact act.grow.not_ge sub

theorem flat_raw (se : Sealed (A ++ [b]) D) (d : Draw A.length b s D P R V)
    (bound : forest (top (A.length+1+P.length) s R) ≤ shift A.length (1+P.length) (forest P))
    (cl : Closes (A ++ [b]) (project A.length V) G) : G ≤ forest P := by
  have z := bound
  rw [← d.high,unpack] at z
  have t := gap_comp P.length (Nat.le_succ A.length) le_rfl (forest P)
  rw [show A.length.succ-A.length=1 by omega,show A.length.succ+P.length-A.length=1+P.length by omega] at t
  rw [← t] at z
  have low : V ≤ shift A.length 1 (forest P) := le_of_not_gt fun m => z.not_gt ((shift_lt_shift _ _).mpr m)
  rw [← unpack D] at se
  have sealed : Sealed (A ++ [b]) (forest P) := by rw [d.first];exact high_closed se (by simp) s
  exact (cl.le_iff sealed).mpr ((project_le _ _ _).mpr low)

theorem flat (ear : Earlier A.length b) (n : Noninc (tokens (priceRow A.length b))) (k : KeyOK A.length s)
    (rows : Rows (A.length+1) D) (se : Sealed (A ++ [b]) D) (d : Draw A.length b s D P R V)
    (bound : AtGate A.length D P R) (cl : Closes (A ++ [b]) (project A.length V) G) : G ≤ forest P :=
  flat_raw se d (cut_raw ear n k rows d.layout ((forest_prefix (D := forest (top _ _ _))
    (high_prefix _ _ _)).trans bound)) cl

theorem margin_no_write (h : Host A b) (o : Current A b t.before) (m : Margin A b t.before)
    (w : Write A b t) : False := by
  have k : KeyOK A.length t.fee := ⟨w.key.2.1,w.key.2.2,w.key.1⟩
  exact w.growth.not_ge (flat h.ear h.sorted k o.fit.2 o.closed w.read
    (margin_at h.ear o k m w.read.openGate.1 w.read.layout w.read.earlier) w.close)

end R5Z.HistStart
