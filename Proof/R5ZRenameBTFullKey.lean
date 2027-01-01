import R5ZRenameBTFullMove
set_option maxHeartbeats 2000000
namespace R5ZRenameBTFull
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun R5ZRenameBT
variable {R : Forest → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

structure Before (s t : Forward) (f : ℕ → ℕ) (u v : Forward) (g : ℕ → ℕ) : Prop where
  left : s.length ≤ u.length
  right : t.length ≤ v.length
  live : ∀ p, Live s p → Live u p
  eq : ∀ p, Live s p → g p = f p

theorem Before.refl (s t : Forward) (f : ℕ → ℕ) : Before s t f s t f :=
  ⟨le_rfl,le_rfl,fun _ => id,fun _ _ => rfl⟩

theorem Before.move (a : Before s t f u v g) (l : Link s t f) :
    Move s t f u v g s.length t.length (u.length-s.length) (v.length-t.length) := by
  refine ⟨le_rfl,le_rfl,(Nat.add_sub_of_le a.left).symm,(Nat.add_sub_of_le a.right).symm,?_,?_⟩
  · intro p h;rw [shiftVal,if_neg h.lt.not_ge];exact a.live _ h
  intro p h;rw [shiftVal,if_neg h.lt.not_ge,shiftVal,if_neg (l.live h).lt.not_ge,a.eq p h]

theorem key_up (r i : ℕ) (X : Forest) : relKey (r+i) (shift r i X) = relKey r X := by
  rw [relKey_eq_map,shift,treeMap_map,relKey_eq_map];congr 1;funext p
  simp only [Function.comp_apply,relLabel,shiftVal];split_ifs <;> simp <;> omega

abbrev Height (R : Forest → Forest → Prop) (s t : Forward) (f : ℕ → ℕ) (n : ℕ) (X Y : Forest) :=
  Align R (s ++ [some n]) (t ++ [some n]) (extend s t f) (n+1) X.cols Y.cols

theorem height_cmp (ord : Preserves R) (l : Link s t f) (h : Link u v g)
    (a : Before s t f u v g) (x : Height R s t f n X Y) (y : Height R u v g m E F) :
    Cmp (shift s.length (u.length-s.length) X) E (shift t.length (v.length-t.length) Y) F := by
  have z := relocate x ((a.move l).push n m) (m+1)
  have w := board_cmp.mpr (compare_all ord z (h.push _) y)
  simpa only [colsUp,← ker_shift_node,R5ZPaste.node_cols] using w

theorem key_cmp (ord : Preserves R) (l : Link s t f) (h : Link u v g)
    (a : Before s t f u v g) (x : Height R s t f n X Y) (y : Height R u v g m E F) :
    Cmp (relKey s.length X) (relKey u.length E) (relKey t.length Y) (relKey v.length F) := by
  have w := height_cmp ord l h a x y
  have e := key_up s.length (u.length-s.length) X
  have z := key_up t.length (v.length-t.length) Y
  rw [Nat.add_sub_of_le a.left] at e
  rw [Nat.add_sub_of_le a.right] at z
  rw [← e,← z]
  constructor <;> rw [relKey_lt_iff,relKey_lt_iff]
  · exact w.lt
  exact w.gt

structure Line (R : Forest → Forest → Prop) (s t : Forward) (f : ℕ → ℕ) (n : ℕ) (es : Slots) : Prop where
  link : Link s t f
  live : ∀ e ∈ es, Live s e.1
  high : ∀ e ∈ es, Height R s t f n e.2.1 e.2.2

theorem Line.drop (l : Line R s t f n es) (k : ℕ) : Line R s t f n (es.drop k) :=
  ⟨l.link,fun _ h => l.live _ (List.mem_of_mem_drop h),fun _ h => l.high _ (List.mem_of_mem_drop h)⟩

theorem forest_cmp (ord : Preserves R) (l : Link s t f) (x : Height R s t f n X Y)
    (y : Height R s t f n E F) : Cmp X E Y F := by
  simpa only [R5ZPaste.node_cols] using board_cmp.mpr (compare_all ord x (l.push _) y)
end R5ZRenameBTFull
