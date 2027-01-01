import R5ZRenameBTFixed

/-! 有限压名逐名不增。 -/
set_option maxHeartbeats 1700000
namespace R5ZRenameBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5Z.Cantor
open R5Z.Cantor.Codec (forests forest_ready forests_ok)
open scoped Ordinal


variable {S : List Forest} {f : Map} {x y a b d : Forest}

open OneY.PairPTO (epsilonAbove_le)
open Ordinal (opow_le_opow_right omega0_pos)

theorem below_index (v : Table.Valid B.score S) {i : ℕ} (e : S[i]? = some x) :
    Small.score i ≤ B.score x := by
  have k := v.fixed x (List.mem_of_getElem? e)
  induction i generalizing x with
  | zero => exact epsilonAbove_le (fixed_gt k) k
  | succ i ih =>
    have l := (List.getElem?_eq_some_iff.mp e).1
    have w := List.getElem?_eq_getElem (show i < S.length by omega)
    have m := List.mem_of_getElem? w
    have a := (v.rank _ m x (List.mem_of_getElem? e)).mp ((Table.lookup_lt v.order w e).mp (by omega))
    exact epsilonAbove_le ((ih w (v.fixed _ m)).trans_lt a) k

theorem lower_value (v : Table.Valid B.score S) {a b : Form Forest}
    (w : Across (Graph S (forests.low S)) a b) : val B.score b ≤ val B.score a := by
  induction w with
  | empty => exact le_rfl
  | entry r =>
    obtain ⟨_,e⟩ := r
    obtain ⟨i,g,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [val_atom,val_atom,forests_ok.tag]
    exact below_index v ((Table.lookup v.order).mp g)
  | join _ _ p q =>
    rw [val_more,val_more];exact add_le_add (opow_le_opow_right omega0_pos p) q

theorem lower_zone (v : Table.Valid B.score S) (w : Related S (forests.low S) x y) : y ≤ x := by
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩,k⟩ := w
  have h := lower_value v k
  rw [(forests_ok.read i).2,(forests_ok.read j).2] at h
  exact not_lt.mp (mt (R5TriProbe.compare i j).mpr h.not_gt)
