import R5ZGraftBTAnchor

/-! 旧预测补到新入口时，对齐的源列在付款根之后。分开处理父 0、母入口和晚于母入口的付款。 -/
set_option maxHeartbeats 1800000
namespace R5ZGraftBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5ZTreeBT
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
open R5ZBTAdmit
variable {d e h v A F G E : Forest} {b : Column} {cs ds bs ts : List Column} {r p n q i j k : ℕ}
variable {c o a z : ColAddr} {x y : Cut} {es : List Forest}

def Barrier (F : Forest) (cs : List Column) := (∀ b ds, cs = b::ds → tokens b ≤ tokens (pair 2)) ∧
  ∀ q j, 2 < q → q ≤ j → j < width F → board cs ≤ board ((F.cols.drop j).map
       (Tree.mapCol (shiftVal q (width F-j))))

theorem larger (l : stays 3 b = true) : tokens (pair 2) < tokens b := by
  cases b with
  | nil => contradiction
  | cons e t => exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (show 2 < e.1 from of_decide_eq_true l)))

theorem edge (u : DoubleBlock d) (a : Admission (anchor n) x d) (w : Barrier x.val.val cs)
    (l : i < width x.val.val) (lt : q < i) (h : 2 ≤ i) (ne : q ≠ 1) :
    board cs ≤ board ((x.val.val.cols.drop (width x.val.val-(i-q))).map (Tree.mapCol (shiftVal q (i-q)))) := by
  let j := width x.val.val - (i-q)
  have t : q < j := by unfold j;omega
  have z : j < width x.val.val := by unfold j;omega
  by_cases b : 2 < q
  · have k := w.2 q j b t.le z
    rw [show width x.val.val-j=i-q by unfold j;omega] at k;exact k
  have g := List.getElem?_eq_getElem (l:=x.val.val.cols) z
  rw [List.drop_eq_getElem_cons z,List.map_cons]
  cases cs with
  | nil => exact le_of_lt List.Lex.nil
  | cons c cs =>
    apply le_of_lt;apply List.Lex.rel;apply lt_of_le_of_lt (w.1 _ _ rfl)
    rcases (show q = 0 ∨ q = 2 by omega) with rfl|rfl
    · rw [Nat.sub_zero]
      rcases (show j = 1 ∨ j = 2 ∨ 2 < j by omega) with e|e|e
      · have y : x.val.val.cols[j] = peak n := Option.some.inj (g.symm.trans (by rw [initial u a,e];rfl))
        rw [y];apply List.Lex.rel
        rcases h.eq_or_lt with f|f
        · apply Prod.Lex.lt_iff.mpr;right
          refine ⟨by change 2 = shiftVal 0 i 0;simpa [shiftVal] using f,?_⟩;rw [topH,List.replicate_succ];rfl
        exact Prod.Lex.lt_iff.mpr (.inl (by change 2 < shiftVal 0 i 0;simpa [shiftVal] using f))
      · have y : x.val.val.cols[j] = doubleRoot := Option.some.inj (g.symm.trans (by rw [initial u a,e];rfl))
        rw [y];rcases h.eq_or_lt with rfl|f
        · exact List.Lex.cons (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (by decide))))
        exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (by change 2 < shiftVal 0 i 0;simpa [shiftVal] using f)))
      have m := (stripe u a).2.2 _ _ e g
      apply larger
      generalize x.val.val.cols[j] = c at m ⊢
      cases c with
      | nil => contradiction
      | cons x xs =>
        have k : 2 ≤ x.1 := of_decide_eq_true m
        exact decide_eq_true (show 3 ≤ shiftVal 0 i x.1 by simp [shiftVal];omega)
    have m := (stripe u a).2.2 _ _ t g
    apply larger
    generalize x.val.val.cols[j] = c at m ⊢
    cases c with
    | nil => contradiction
    | cons x xs =>
      have k : 2 ≤ x.1 := of_decide_eq_true m
      exact decide_eq_true (show 3 ≤ shiftVal 2 (i-2) x.1 by rw [shiftVal,if_pos k];omega)
end R5ZGraftBT
