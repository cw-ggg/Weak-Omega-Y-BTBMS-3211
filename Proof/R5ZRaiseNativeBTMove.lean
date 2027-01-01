import R5ZRaisedBT
import R5ZRenameBTFull
set_option maxHeartbeats 2200000
namespace R5ZRaiseNativeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRenameBTFull (Move colsUp exit_up paint_up no_port movedSlots)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

/-- 旧零不动，孩子内部正号与相对价尾随片首移动。 -/
theorem put_up (l : r ≤ a) (pos : 0 < r) (p i : ℕ) (w : Layer) :
    colsUp r i (putLayer a p w) = putLayer (a+i) (shiftVal r i p) w := by
  obtain ⟨es,v⟩ := w
  induction es generalizing a with
  | nil => exact paint_up l p i _
  | cons d es ih =>
    have t : shiftVal r i ∘ shiftVal 1 (a-1) = shiftVal 1 (a+i-1) := by
      funext x;simp only [shiftVal,Function.comp_apply];split_ifs <;> omega
    rw [put_cons,put_cons,colsUp,List.map_append,List.map_cons,
      show a+i+d.cols.length = a+d.cols.length+i by omega,← ih (by omega),
      ← ker_map_cols,shift,treeMap_map,t]
    simp only [pair,bare,lowRoot,List.cons_append,List.nil_append,treeMapCol_eq_map,List.map_cons,List.map_nil]
    rw [show shiftVal r i 0 = 0 from if_neg pos.not_ge];rfl

theorem no_trigger (C : Column) (h : trigger true C = none) (pos : 0 < r) (i : ℕ) :
    trigger true (Tree.mapCol (shiftVal r i) C) = none := by
  cases C with
  | nil => rfl
  | cons e C =>
    obtain ⟨p,⟨xs⟩⟩ := e
    cases xs with
    | cons => rfl
    | nil =>
      cases C with
      | nil => contradiction
      | cons e C =>
        obtain ⟨q,⟨ys⟩⟩ := e
        have eq : shiftVal r i q = 0 ↔ q = 0 := by unfold shiftVal;split <;> omega
        cases q with
        | zero => rw [treeMapCol_eq_map,List.map_cons,List.map_cons,show shiftVal r i 0 = 0 from if_neg pos.not_ge];cases ys <;> cases C <;> first | rfl | contradiction
        | succ q =>
          obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (mt eq.mp (by omega))
          rw [treeMapCol_eq_map,List.map_cons,List.map_cons,e];rfl

theorem source_up (es : Slots) (r d i j : ℕ) :
    Tree.mapCol (shiftVal r i) (src es) = src (movedSlots r d i j es) := by
  simp only [treeMapCol_eq_map,src,movedSlots,List.map_map];rfl

theorem target_up (h : Move s t f u v g r d i j) (l : ∀ e ∈ es, Live s e.1) :
    Tree.mapCol (shiftVal d j) (dst f es) = dst g (movedSlots r d i j es) := by
  simp only [treeMapCol_eq_map,dst,movedSlots,List.map_map,Function.comp_def]
  apply List.map_congr_left;intro e m;rw [h.agree _ (l _ m)];rfl

theorem relocate (a : Align R s t f n cs ds) (h : Move s t f u v g r d i j) (m : ℕ) (pos : 0 < r) :
    Align R u v g m (colsUp r i cs) (colsUp d j ds) := by
  induction a generalizing u v g m with
  | nil => exact .nil
  | @keep s t f n cs ds es x y l _ _ ir it =>
    simp only [colsUp,List.map_cons,source_up es r d i j,target_up h l]
    refine .keep _ (by rw [← source_up];exact no_trigger _ x pos _) (by rw [← target_up h l];exact no_port _ y _ _)
      ?_ ?_ (it (h.push _ _) _)
    · intro e k;obtain ⟨w,b,rfl⟩ := List.mem_map.mp k;exact h.live _ (l _ b)
    intro e k;obtain ⟨w,b,rfl⟩ := List.mem_map.mp k
    simp only [shift,ker_map_cols];exact ir _ b (h.push _ _) _
  | @gap s t f n cs ds p C as bs w l trig inv rel x y _ it =>
    have eq := put_up h.old pos p i w
    rw [inv,colsUp,List.map_cons,← h.left] at eq
    have tr : trigger true (Tree.mapCol (shiftVal r i) C) = some (shiftVal r i p) := by
      rcases trigger_iff.mp trig with rfl|⟨_,rfl⟩
      · rfl
      rw [treeMapCol_eq_map,show pair p = [(p,.empty),(0,.empty)] from rfl,List.map_cons,List.map_cons,
        show shiftVal r i 0 = 0 from if_neg pos.not_ge];rfl
    simp only [colsUp,List.map_cons,List.map_append]
    rw [paint_up h.new,← h.right]
    have e := exit_up y d j
    rw [← h.agree _ l] at e
    change Align R _ _ _ _ _ (bare (shiftVal d j (f p)) :: _)
    rw [← h.agree _ l]
    exact .gap (h.live _ l) tr eq.symm rel (exit_up x r i) e (by simp only [List.length_map];exact it (h.skip _ _) _)
end R5ZRaiseNativeBT
