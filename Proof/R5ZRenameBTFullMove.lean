import R5ZRenameBT
set_option maxHeartbeats 2000000
namespace R5ZRenameBTFull
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun R5ZRenameBT
variable {R : Forest → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

/-- 两侧分别插入若干栈位，保留旧活动父号的配对。 -/
structure Move (s t : Forward) (f : ℕ → ℕ) (u v : Forward) (g : ℕ → ℕ) (r d i j : ℕ) : Prop where
  old : r ≤ s.length
  new : d ≤ t.length
  left : u.length = s.length + i
  right : v.length = t.length + j
  live : ∀ p, Live s p → Live u (shiftVal r i p)
  agree : ∀ p, Live s p → g (shiftVal r i p) = shiftVal d j (f p)

theorem Move.push (h : Move s t f u v g r d i j) (n m : ℕ) :
    Move (s ++ [some n]) (t ++ [some n]) (extend s t f)
      (u ++ [some m]) (v ++ [some m]) (extend u v g) r d i j := by
  have x := h.old;have y := h.new
  refine ⟨by simp;omega,by simp;omega,by simp [h.left];omega,by simp [h.right];omega,?_,?_⟩
  · intro p l
    rcases l.split with z|rfl
    · exact (h.live _ z).append _
    rw [shiftVal,if_pos x,← h.left];exact ⟨m,List.getElem?_concat_length⟩
  intro p l
  rcases l.split with z|rfl
  · rw [extend,if_pos (h.live _ z).lt,extend,if_pos z.lt,h.agree _ z]
  simp [extend,shiftVal,x,y,h.left,h.right]

theorem Move.skip (h : Move s t f u v g r d i j) (a b : ℕ) :
    Move (skip s a) (skip t b) f (skip u a) (skip v b) g r d i j := by
  have x := h.old;have y := h.new
  refine ⟨by simp [R5ZZoneBTRun.skip];omega,by simp [R5ZZoneBTRun.skip];omega,
    by simp [R5ZZoneBTRun.skip,h.left];omega,by simp [R5ZZoneBTRun.skip,h.right];omega,
    fun _ l => (h.live _ (unskip l)).append _,fun _ l => h.agree _ (unskip l)⟩

abbrev colsUp (r i : ℕ) := List.map (Tree.mapCol (shiftVal r i))

theorem exit_up (h : Exit p cs) (r i : ℕ) : Exit (shiftVal r i p) (colsUp r i cs) := by
  intro q e
  cases cs with
  | nil => contradiction
  | cons c cs =>
    cases c with
    | nil => contradiction
    | cons x c =>
      obtain rfl := Option.some.inj e
      exact ker_shiftVal_strictMono r i (h x.1 rfl)

theorem paint_up (l : r ≤ a) (p i : ℕ) (cs : List Column) :
    (paintAll a p cs).map (Tree.mapCol (shiftVal r i)) = paintAll (a+i) (shiftVal r i p) cs := by
  rw [paintAll,List.map_map]
  apply List.map_congr_left
  intro c _
  cases c with
  | nil => rfl
  | cons e c =>
    simp only [Function.comp_apply,paint_ne (List.cons_ne_nil _ _),raiseCol,treeMapCol_map]
    congr 1;funext x;simp [push,shiftVal,show r ≤ x+a by omega,Nat.add_assoc]

theorem no_port (c : Column) (h : port c = none) (r i : ℕ) : port (Tree.mapCol (shiftVal r i) c) = none := by
  cases c with
  | nil => rfl
  | cons e c =>
    obtain ⟨p,⟨as⟩⟩ := e
    cases c with
    | cons => cases as <;> rfl
    | nil => cases as with
      | nil => contradiction
      | cons => rfl

def movedSlots (r d i j : ℕ) (es : Slots) : Slots := es.map fun e =>
  (shiftVal r i e.1, shift r i e.2.1, shift d j e.2.2)

theorem source_up (es : Slots) (r d i j : ℕ) :
    Tree.mapCol (shiftVal r i) (src es) = src (movedSlots r d i j es) := by
  simp only [treeMapCol_eq_map,src,movedSlots,List.map_map];rfl

theorem target_up (h : Move s t f u v g r d i j) (l : ∀ e ∈ es, Live s e.1) :
    Tree.mapCol (shiftVal d j) (dst f es) = dst g (movedSlots r d i j es) := by
  simp only [treeMapCol_eq_map,dst,movedSlots,List.map_map,Function.comp_def]
  apply List.map_congr_left;intro e m;rw [h.agree _ (l _ m)];rfl

theorem relocate (a : Align R s t f n cs ds) (h : Move s t f u v g r d i j) (m : ℕ) :
    Align R u v g m (colsUp r i cs) (colsUp d j ds) := by
  induction a generalizing u v g m with
  | nil => exact .nil
  | @keep s t f n cs ds es x y l _ _ ir it =>
    simp only [colsUp,List.map_cons,source_up es r d i j,target_up h l]
    refine .keep _ (by rw [← source_up];exact no_port _ x _ _) (by rw [← target_up h l];exact no_port _ y _ _)
      ?_ ?_ (it (h.push _ _) _)
    · intro e k;obtain ⟨w,b,rfl⟩ := List.mem_map.mp k;exact h.live _ (l _ b)
    intro e k;obtain ⟨w,b,rfl⟩ := List.mem_map.mp k
    simp only [shift,ker_map_cols];exact ir _ b (h.push _ _) _
  | @gap s t f n cs ds p as bs l rel x y _ it =>
    simp only [colsUp,List.map_cons,List.map_append]
    rw [paint_up h.old,paint_up h.new,← h.left,← h.right]
    have e := exit_up y d j
    rw [← h.agree _ l] at e
    change Align R _ _ _ _ (bare (shiftVal r i p) :: _) (bare (shiftVal d j (f p)) :: _)
    rw [← h.agree _ l];exact .gap (h.live _ l) rel (exit_up x r i) e (it (h.skip _ _) _)
end R5ZRenameBTFull
