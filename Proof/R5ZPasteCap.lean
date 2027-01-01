import R5ZPasteEdit

/-! 将 letters.cpp 的末笔分支落实到实际普通步。 -/
set_option maxHeartbeats 1800000
namespace R5ZPaste
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (code bare duo child)
open R5WReselectReview (Cut)
open R5ZFan
open R4Validity (enc col)
open BTBMS (Tree Forest shiftVal)
open BTBMS.Scan
variable {w : ℕ} {x : Cut}

theorem shifted (l : 0 < w) : shiftVal 1 (w-1) ∘ Nat.succ = shiftVal 0 w := by
  funext i;simp [shiftVal];omega

theorem shifted_col (l : 0 < w) (c : BTBMS.Column) :
    Tree.mapCol (shiftVal 1 (w-1)) (Tree.mapCol Nat.succ c) = Tree.mapCol (shiftVal 0 w) c := by
  rw [treeMapCol_map,shifted l]

theorem shifted_list (l : 0 < w) (cs : List BTBMS.Column) :
    (cs.map (Tree.mapCol Nat.succ)).map (Tree.mapCol (shiftVal 1 (w-1))) =
      cs.map (Tree.mapCol (shiftVal 0 w)) := by
  rw [List.map_map];exact List.map_congr_left fun c _ => shifted_col l c

theorem col_last (c : BTBMS.Column) (p : ℕ) (H : Forest) (f : ℕ → ℕ) :
    col (Tree.mapCol f (c ++ [(p,H)])) = (col (Tree.mapCol f c)).snoc (f p+1) (enc (Tree.map f H)) := by
  rw [treeMapCol_eq_map,List.map_append,← treeMapCol_eq_map,List.map_singleton]
  exact R4Validity.col_snoc _ _ _

theorem keep_iff (c : BTBMS.Column) (k : Keep c) : ∃ p, c = [(p,.empty)] := by
  obtain ⟨⟨p,H⟩,e⟩ := List.length_eq_one_iff.mp k.1
  rw [e] at k;exact ⟨p,by rw [e,show H = .empty from k.2]⟩

theorem cap_edit (l : 0 < w) (E : Forest) :
    let a := enc (shift 0 w E)
    let b := enc (shift 1 (w-1) (capBT E))
    a = b ∨ Edit (w+1) a b := by
  induction E using (measure (fun t : Forest => sizeOf t)).wf.induction with
  | h E ih =>
    obtain ⟨cs⟩ := E
    rcases List.eq_nil_or_concat cs with rfl|⟨cs,c,rfl⟩
    · left;rw [show Tree.node ([] : List BTBMS.Column) = Tree.empty from rfl,cap_empty];rfl
    rw [List.concat_eq_append] at ih ⊢
    dsimp only
    rw [cap_snoc,shift,shift,Tree.map,Tree.map,treeMapCols_eq_map,treeMapCols_eq_map,List.map_append,
      List.map_append,List.map_singleton,List.map_singleton,shifted_list l,R4Validity.enc_snoc,R4Validity.enc_snoc]
    rcases List.eq_nil_or_concat c with rfl|⟨c,⟨p,H⟩,rfl⟩
    · left;rfl
    have a := ih H (by
      have m := List.sizeOf_lt_of_mem (show (p,H) ∈ c.concat (p,H) by simp)
      have t := List.sizeOf_lt_of_mem (show c.concat (p,H) ∈ cs ++ [c.concat (p,H)] by simp)
      change sizeOf H < sizeOf (Tree.node (cs ++ [c.concat (p,H)]))
      simp at m t ⊢;omega)
    rw [List.concat_eq_append,cap_col,col_last,tip,col_last,shifted_col l]
    split
    · next k =>
      obtain ⟨q,rfl⟩ := keep_iff c k.1
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj k.2
      rw [cap_empty,show shiftVal 1 (w-1) 0 = 0 from rfl,show shiftVal 0 w 0 = w by simp [shiftVal]]
      right
      have z (f : ℕ → ℕ) : enc (Tree.map f Tree.empty) = .nil := R4Validity.enc_empty
      have b : col (Tree.mapCol (shiftVal 0 w) [(q,Tree.empty)]) = bare (shiftVal 0 w q+1) := by
        rw [show [(q,Tree.empty)] = [] ++ [(q,Tree.empty)] from rfl,col_last,z];rfl
      rw [b,z,z];exact .last _ _
    · rw [show shiftVal 1 (w-1) (p+1) = shiftVal 0 w p from congrFun (shifted l) p]
      rcases a with v|v
      · left;rw [shift,shift] at v;rw [v]
      exact .inr (.inside _ _ _ v)
end R5ZPaste
