import R5ZRaisedBTOrder
set_option maxHeartbeats 2200000
namespace R5ZRaisedBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial (paintAll)
open R5ZTreeBT (Ready packet)
open R5Z.Cantor (Named)
variable {R : Layer → Forest → Prop} {s t : Forward} {f : ℕ → ℕ} {n p r q : ℕ}
  {cs ds : List Column} {c d : Column} {es : Slots} {x : Forest} {u v : Layer}

theorem entry_lt (g : trigger true c = some p) (h : trigger true ((p,x)::d) = none) :
    tokens c < tokens ((p,x)::d) := by
  have m : tokens (pair p) < tokens ((p,x)::d) := by
    obtain ⟨xs⟩ := x
    cases xs with
    | cons => exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,(board_lt _ _).mpr List.Lex.nil⟩))
    | nil =>
      cases d with
      | nil => contradiction
      | cons e d =>
        apply List.Lex.cons
        rcases (R5ZTreeBT.min_token e).eq_or_lt with eq|lt
        · obtain rfl := (toLex.injective eq).symm
          cases d with
          | nil => contradiction
          | cons => exact List.Lex.cons List.Lex.nil
        exact List.Lex.rel lt
  rcases trigger_iff.mp g with rfl|⟨_,rfl⟩
  · exact lt_trans (show tokens (bare p) < tokens (pair p) from List.Lex.cons List.Lex.nil) m
  exact m

theorem mixed (w : Link s t f) (l : Live s p) (g : trigger true c = some p)
    (r : ∀ e ∈ es, Live s e.1) (h : trigger true (src es) = none) (k : port (dst f es) = none) :
    Cmp (tokens c) (tokens (src es)) (tokens (bare (f p))) (tokens (dst f es)) := by
  cases es with
  | nil => apply Cmp.flip;rcases trigger_iff.mp g with rfl|⟨_,rfl⟩ <;> exact .less List.Lex.nil List.Lex.nil
  | cons e es =>
    have j := r _ (.head _)
    rcases lt_trichotomy p e.1 with a|rfl|a
    · rcases trigger_iff.mp g with rfl|⟨_,rfl⟩ <;>
        exact .less (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl a)))
          (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (w.lt _ _ l j a))))
    · exact .less (entry_lt g h) (bare_lt k)
    apply Cmp.flip
    rcases trigger_iff.mp g with rfl|⟨_,rfl⟩ <;>
      exact .less (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl a)))
        (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (w.lt _ _ j l a))))

theorem neq (g : trigger true c = some p) (h : trigger true d = none) : tokens c ≠ tokens d := by
  intro e;obtain rfl := tokens_inj e;rw [g] at h;contradiction

theorem piece_lt (l : p < r) (e : Exit p cs) (w : Exit p ds)
    (a : Ready u) (b : Ready v) (k : Named.Before (packet u) (packet v)) :
    board (putLayer r p u ++ cs) < board (putLayer r p v ++ ds) := by
  have z := R5ZTreeBT.put_lt k a.shape b.shape l
  rw [a.back,b.back] at z
  apply lt_of_not_ge
  intro h
  have t := segment_mono p h
  have au := a.shape.blocks;rw [a.back] at au
  have bv := b.shape.blocks;rw [b.back] at bv
  rw [(split_segment (R5ZTreeBT.put_high l au) e).1,(split_segment (R5ZTreeBT.put_high l bv) w).1] at t
  exact t.not_gt z

structure Preserves (R : Layer → Forest → Prop) : Prop where
  ready : ∀ ⦃x a⦄, R x a → Ready x
  order : ∀ ⦃x a y b⦄, R x a → R y b → (Named.Before (packet x) (packet y) ↔ a < b)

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
    | gap g j => apply Cmp.flip;exact (mixed w g j l h k).diff (neq j h)
    | keep us _ _ r b e =>
      refine (rows w l r ?_).cons (it (w.push _) e)
      intro x m y j
      have z := board_cmp.mpr (ir x m (w.push _) (b y j))
      simpa only [R5ZPaste.node_cols] using z
  | @gap s t f n cs ds p c xs ys x l h inv g ex ey _ it =>
    cases u with
    | nil => apply Cmp.flip;exact .less List.Lex.nil List.Lex.nil
    | keep _ j k r => exact (mixed w l h r j k).diff (neq h j)
    | @gap _ _ _ _ as bs q d us vs y r j jnv b ea eb z =>
      rcases lt_trichotomy p q with a|rfl|a
      · rcases trigger_iff.mp h with rfl|⟨_,rfl⟩ <;> rcases trigger_iff.mp j with rfl|⟨_,rfl⟩ <;>
          exact .less (List.Lex.rel (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl a))))
          (List.Lex.rel (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (w.lt _ _ l r a)))))
      · rw [← List.cons_append,← List.cons_append,← inv,← jnv]
        rcases Named.trichotomy (packet x) (packet y) with a|a|a
        · exact .less (piece_lt l.lt ex ea (o.ready g) (o.ready b) a)
            (gap_strict (w.live l).lt ey eb ((o.order g b).mp a))
        · obtain rfl : x = y := (o.ready g).back.symm.trans ((congrArg R5ZTreeBT.unpack a).trans (o.ready b).back)
          have eq : (.node ([]::ys) : Forest) = .node ([]::vs) := by
            rcases lt_trichotomy (.node ([]::ys) : Forest) (.node ([]::vs)) with v|v|v
            · exact (v.not_gt ((o.order b g).mp ((o.order g b).mpr v))).elim
            · exact v
            exact (v.not_gt ((o.order g b).mp ((o.order b g).mpr v))).elim
          obtain rfl := (List.cons.inj (Tree.node.inj eq)).2
          obtain ⟨rfl,rfl⟩ := List.cons.inj (inv.symm.trans jnv)
          exact equal_gap (it (w.skip _ _) z) _ (bare (f p) :: paintAll t.length (f p) ys)
        apply Cmp.flip
        exact .less (piece_lt l.lt ea ex (o.ready b) (o.ready g) a)
          (gap_strict (w.live l).lt eb ey ((o.order b g).mp a))
      apply Cmp.flip
      rcases trigger_iff.mp h with rfl|⟨_,rfl⟩ <;> rcases trigger_iff.mp j with rfl|⟨_,rfl⟩ <;>
        exact .less (List.Lex.rel (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl a))))
          (List.Lex.rel (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (w.lt _ _ r l a)))))
end R5ZRaisedBT
