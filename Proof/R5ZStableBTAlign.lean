import R5ZStableBTNames

/-! 在上层补回双裸首列并给各父加一，所得对齐就是按同一低册换名。 -/
set_option maxHeartbeats 2100000
namespace R5ZStableBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaiseDescBT R5ZRaisedBT
open R5ZTreeBT (book)
open R5Z.Cantor (B)
open R5Z.Cantor.Codec (forests)
open R5ZRenameBTFull (Move colsUp)
variable {d e y : Forest} {cs ds : List Column} {c : Column} {s t : Forward} {n p : ℕ}
  {f : ℕ → ℕ} {b : Book} {S : List Forest} {g : R5ZRenameBT.Map}

theorem skip_clear (u : ClearPairs (bare p :: cs)) : ClearPairs (cs.dropWhile (stays p)) := by
  cases u with
  | skip k => exact k
  | keep g => contradiction

theorem keep_clear (g : trigger true c = none) (u : ClearPairs (c::cs)) :
    (∀ e ∈ c, ClearPairs e.2.cols) ∧ ClearPairs cs := by
  cases u with
  | skip => contradiction
  | keep _ a j => exact ⟨a,j⟩

theorem plain_align (v : R5Z.Cantor.Table.Valid B.score b.old) (a : Align (Charged b) s t f n cs ds)
    (h : ClearPairs cs) : R5ZRenameBT.Align (R5ZRenameBT.Related b.old (forests.low b.old)) s t f n cs ds := by
  induction a with
  | nil => exact .nil
  | @keep s t f n cs ds es q r l _ _ ir it =>
    obtain ⟨x,z⟩ := keep_clear q h
    exact .keep es (port_none q) r l (fun e m => ir e m (x _ (List.mem_map_of_mem m))) (it z)
  | @gap s t f n cs ds p c xs ys w l tr inv rel ex ey _ ih =>
    have bl := rel.ready.shape.blocks;rw [rel.ready.back] at bl
    obtain ⟨ks,u⟩ := w
    cases ks with
    | cons k ks =>
      rw [put_cons,List.cons_append] at inv
      obtain rfl := (List.cons.inj inv).1
      cases h with
      | keep g => contradiction
    | nil =>
      have base : R5ZTreeBT.Base u := bl.1
      rcases base with rfl|⟨bs,j⟩
      · contradiction
      obtain ⟨us⟩ := u;change us = _ at j;subst us
      obtain ⟨rfl,rfl⟩ := List.cons.inj (show bare p :: R5ZBTMaterial.paintAll s.length p bs = c::xs from inv)
      have z := skip_clear h;rw [(split_paint l.lt _ ex).2] at z
      exact .gap l (plain_price v rel) ex ey (by simp only [R5ZBTMaterial.paintAll,List.length_map] at ih;exact ih z)

abbrev TailAlign (S : List Forest) (g : R5ZRenameBT.Map) (cs ds : List Column) :=
  R5ZRenameBT.Align (R5ZRenameBT.Related S g) [some 0,some 1] [some 0,some 1]
    (extend [some 0] [some 0] id) 2 cs ds

theorem tail_align (u : DoubleBlock d) (r : R5ZRenameBT.Result S g d e) :
    TailAlign S g d.cols.tail e.cols.tail := by
  obtain ⟨xs,k⟩ := u.start
  have a := r.aligned
  generalize d.cols = us at a k ⊢
  generalize e.cols = vs at a ⊢
  cases a with
  | nil => contradiction
  | gap => simp [bare,doubleRoot,lowRoot] at k
  | keep _ _ _ _ _ t => exact t

theorem move : Move [none,some 0] [some 0] (·-1) [some 0,some 1] [some 0,some 1]
    (extend [some 0] [some 0] id) 1 0 0 1 := by
  have k (p) (m : Live [none,some 0] p) : p = 1 := by
    have l : p < 2 := m.lt
    rcases (show p = 0 ∨ p = 1 by omega) with rfl|rfl
    · obtain ⟨_,q⟩ := m;simp at q
    rfl
  refine ⟨by decide,by decide,rfl,rfl,fun p m => ?_,fun p m => ?_⟩
  · rw [k p m];exact ⟨1,rfl⟩
  rw [k p m];rfl

/-- convert.cpp 的正向加号，输入首列为空时即 encodeHead。 -/
def encodeHead (y : Forest) : Forest := .node (doubleRoot :: y.cols.tail.map (Tree.mapCol Nat.succ))

theorem raised_align (r : Raised b d y) (h : ClearPairs d.cols.tail) :
    TailAlign b.old (forests.low b.old) d.cols.tail (encodeHead y).cols.tail := by
  have a := R5ZRaiseNativeBT.relocate r.align move 2 (by decide)
  rw [colsUp,show shiftVal 1 0 = id from funext (shiftVal_zero 1),
    show Tree.mapCol (α:=ℕ) id = id from funext treeMapCol_id,List.map_id] at a
  have eq : shiftVal 0 1 = Nat.succ := by funext x;simp [shiftVal]
  rw [colsUp,eq] at a
  exact plain_align r.order.old a h

theorem same_tail (v : R5Z.Cantor.Table.Valid B.score S) (a : TailAlign S (forests.low S) cs ds)
    {bs : List Column} (t : TailAlign S (forests.low S) cs bs) : ds = bs := by
  have h := R5ZRenameBT.compare_all
    (fun _ _ _ _ p q => R5ZRenameBT.Related.lt (R5ZRenameBT.On.low v) v p q) a (root_link.push 1) t
  exact Tree.node.inj ((R5ZRenameBT.board_cmp.mpr h).eq.mp rfl)

theorem raised_rename (r : Raised b d y) (h : ClearPairs d.cols.tail) (sub : atoms d ⊆ b.old) :
    R5ZRenameBT.Result b.old (forests.low b.old) d (encodeHead y) := by
  have v := r.order.old
  obtain ⟨e,k⟩ := R5ZRenameBT.actual (R5ZRenameBT.On.low v) v r.block sub
  have a := same_tail v (tail_align r.block.1 k) (raised_align r h)
  obtain ⟨cs,g⟩ := (R5ZRenameBT.shape k r.block.1).1.start
  have eq : e = encodeHead y := by
    rw [g,List.tail_cons] at a
    rw [← R5ZPaste.node_cols e,g,a];rfl
  rw [← eq];exact k

theorem raised_lower (r : Raised (book d) d y) (h : ClearPairs d.cols.tail) :
    lower d = some (encodeHead y) := by
  have eq := (books r.block h).1
  have k := (raised_rename r h (by rw [eq];exact List.Subset.refl _)).run
  rw [eq] at k;rw [R5ZRenameBT.lower_eq];exact k

end R5ZStableBT
