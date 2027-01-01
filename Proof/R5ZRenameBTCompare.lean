import R5ZRenameBTRow

/-! 同一保序关系下任意两个改写的比较。 -/
set_option maxHeartbeats 1800000
namespace R5ZRenameBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun

variable {R : Forest → Forest → Prop} {s t : Forward} {f : ℕ → ℕ} {n : ℕ}
  {cs ds : List Column} {vs : List Forest} {c : Column} {z : Back}





def Preserves (R : Forest → Forest → Prop) :=
  ∀ ⦃x a y b⦄, R x a → R y b → (x < y ↔ a < b)

theorem compare_all (o : Preserves R) (v : Align R s t f n cs ds) (w : Link s t f)
    {as bs : List Column} (u : Align R s t f n as bs) :
    Cmp (board cs) (board as) (board ds) (board bs) := by
  induction v generalizing as bs with
  | nil =>
    cases u with
    | nil => exact ⟨Iff.rfl,Iff.rfl⟩
    | keep | gap => exact .less List.Lex.nil List.Lex.nil
  | @keep s t f n cs ds es h k l _ _ ir it =>
    cases u with
    | nil => apply Cmp.flip;exact .less List.Lex.nil List.Lex.nil
    | gap g => apply Cmp.flip;exact (mixed w g l h k).diff (neq _ h)
    | keep us _ _ r b e =>
      refine (rows w l r ?_).cons (it (w.push _) e)
      intro x m y j
      have z := board_cmp.mpr (ir x m (w.push _) (b y j))
      simpa only [R5ZPaste.node_cols] using z
  | @gap s t f n cs ds p xs ys l g ex ey _ it =>
    cases u with
    | nil => apply Cmp.flip;exact .less List.Lex.nil List.Lex.nil
    | keep _ h k r => exact (mixed w l r h k).diff (neq _ h)
    | @gap _ _ _ _ as bs q us vs r b ea eb z =>
      rcases lt_trichotomy p q with a|rfl|a
      · exact .less (List.Lex.rel (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl a))))
          (List.Lex.rel (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (w.lt _ _ l r a)))))
      · have cmp := Cmp.mk (o g b) (o b g)
        rcases lt_trichotomy (.node ([]::xs) : Forest) (.node ([]::us)) with a|a|a
        · exact .less (gap_strict l.lt ex ea a) (gap_strict (w.live l).lt ey eb (cmp.lt.mp a))
        · have e := cmp.eq.mp a
          obtain rfl := (List.cons.inj (Tree.node.inj a)).2
          obtain rfl := (List.cons.inj (Tree.node.inj e)).2
          exact equal_gap (it (w.skip _ _) z) (bare p :: paintAll s.length p xs)
            (bare (f p) :: paintAll t.length (f p) ys)
        apply Cmp.flip
        exact .less (gap_strict l.lt ea ex a) (gap_strict (w.live l).lt eb ey (cmp.gt.mp a))
      apply Cmp.flip
      exact .less (List.Lex.rel (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl a))))
        (List.Lex.rel (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (w.lt _ _ r l a)))))

end R5ZRenameBT
