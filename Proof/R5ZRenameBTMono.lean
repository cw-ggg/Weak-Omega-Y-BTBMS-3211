import R5ZRenameBTDown

/-! 实际压名不会增加字母的相对序和首材料。 -/
set_option maxHeartbeats 1800000
namespace R5ZRenameBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun

variable {R : Forest → Forest → Prop} {s t : Forward} {f : ℕ → ℕ} {n : ℕ}
  {cs ds : List Column} {vs : List Forest} {c : Column} {z : Back}




theorem row_le {es : Slots} (l : ∀ e ∈ es, Live s e.1) (h : ∀ e ∈ es, e.2.2 ≤ e.2.1)
    (fix : ∀ p, Live s p → f p = p) : tokens (dst f es) ≤ tokens (src es) := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    change toLex (f e.1,e.2.2) :: tokens (dst f es) ≤ toLex (e.1,e.2.1) :: tokens (src es)
    rw [fix _ (l _ (.head _))]
    rcases (h _ (.head _)).eq_or_lt with a|a
    · rw [a];exact List.cons_le_cons _ (ih (fun _ m => l _ (.tail _ m)) (fun _ m => h _ (.tail _ m)))
    exact le_of_lt (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,a⟩)))

theorem no_increase (h : ∀ x y, R x y → y ≤ x) (a : Align R s t f n cs ds)
    (e : t = s) (fix : ∀ p, Live s p → f p = p) : board ds ≤ board cs := by
  induction a with
  | nil => exact le_rfl
  | @keep s t f n cs ds es _ _ l _ _ ir it =>
    subst t
    have k (p) (m : Live (s ++ [some n]) p) : extend s s f p = p := by
      rcases m.split with g|rfl
      · rw [extend,if_pos g.lt,fix p g]
      simp [extend]
    have v : ∀ e ∈ es, e.2.2 ≤ e.2.1 := by
      intro u m;simpa only [R5ZPaste.node_cols] using (board_le _ _).mpr (ir _ m rfl k)
    rcases (row_le l v fix).eq_or_lt with eq|lt
    · change tokens (dst f es) :: board ds ≤ tokens (src es) :: board cs
      rw [eq];exact List.cons_le_cons _ (it rfl k)
    exact le_of_lt (List.Lex.rel lt)
  | @gap s t f n cs ds p xs ys l g ex ey _ it =>
    subst t
    rw [fix _ l] at ey ⊢
    rcases (h _ _ g).eq_or_lt with z|z
    · obtain rfl := (List.cons.inj (Tree.node.inj z)).2
      rw [← not_lt]
      exact mt (cancel (bare p :: paintAll s.length p ys) cs ds).mp
        (it rfl (fun k m => fix _ (unskip m))).not_gt
    exact (gap_strict l.lt ey ex z).le

open R5Z.Cantor (B)
open R5Z.Cantor.Codec (forests)

theorem result_le {S : List Forest} {x y : Forest} (v : R5Z.Cantor.Table.Valid B.score S)
    (r : Result S (forests.low S) x y) : y ≤ x := by
  have k := no_increase (fun _ _ g => lower_zone v g) r.aligned rfl (fun _ _ => rfl)
  simpa only [R5ZPaste.node_cols] using (board_le _ _).mpr k

theorem primary_bound {x y : Forest} (u : Supplied x) (l : lower x = some y) :
    y ≤ x ∧ primary y < (R5WEqualityWindow.term (mu x + 1)).val := by
  have r := lowered u l
  have a := result_le (R5ZBTZone.valid (standard u)) r
  exact ⟨a,((primary_mono (shape r u.1).1 u.1 a).trans (best_primary u.1)).trans_lt (bound u)⟩
end R5ZRenameBT
