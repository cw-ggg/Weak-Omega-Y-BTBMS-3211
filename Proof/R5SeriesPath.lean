import R5PointAnchorOuter

/-! 从 F 的第 k 项到 L_k 尾接任意正数个裸头的普通标准路径。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Series.Ord
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second
open LetterHeight (pile ready extra shell)
open R5TriProbe (R)
open R5WReselectReview (Cut)
noncomputable section

def H (k : ℕ) := (pile 1 k).snoc (bare 2)
def slot (k : ℕ) : Column := .snoc .nil 1 (H k)

theorem node_eq (k : ℕ) : R5PointAnchor.code (R5TriProbe.node k) = one.snoc (slot k) :=
  R5TriProbe.code_L k

theorem predecessor (k : ℕ) : R5PointAnchor.code (R5TriProbe.child (k+1) 0) =
    wrap (pile 1 (k+1)) := R5TriProbe.code_A _ _

theorem extra_path (k : ℕ) : R4Prefix.Path (extra k .nil)
    (R5PointAnchor.code (R5TriProbe.child (k+1) 0)) := by
  rw [predecessor]
  have e : R4Prefix.Path (shell k (pile (k+2) k)) (wrap (pile 1 (k+1))) :=
    .single ⟨by simp [wrap],1,LetterHeight.from_star k⟩
  have t := (walk_path (LetterHeight.cut_shell k)).trans e
  have u := t.head (show Raw.Step (extra k (pile (k+3) k)) (shell k .nil)
    from ⟨by simp [shell,wrap],1,LetterHeight.via_zero k⟩)
  have v : Trim.Cut 0 k (extra k (pile (k+3) k)) (extra k .nil) := by
    apply Trim.Cut.inside one .nil 1
    apply Trim.Cut.inside (H k) .nil (k+3)
    rw [show 0 + one.columns.length + 1 + (H k).columns.length + 1 = k+3+1 by
      simp [one,H,Expr.columns];omega]
    exact LetterHeight.cut_pile _ _
  exact (walk_path v.walk).trans u

theorem split (k : ℕ) : R4Prefix.Path (one.snoc ((slot k).snoc 1 (H k)))
    (R5PointAnchor.code (R5TriProbe.child (k+1) 0)) := by
  have e : Raw.fs (extra k .nil) 1 = some (wrap ((H k).snoc (bare 2))) := by
    have t := R4Lower.same_one (f:=⟨one,.nil,1⟩) (u:=1) rfl (R4Lower.Shell.one 1) k
    rw [show R4Lower.addr 1 k = k+3 by unfold R4Lower.addr;omega] at t
    exact t
  have u := (extra_path k).head (show Raw.Step (wrap ((H k).snoc (bare 2))) (extra k .nil)
    from ⟨by simp [extra,wrap],1,e⟩)
  exact u.head ⟨by simp,1,LetterHeight.special one .nil 0 (H k) 2 (by decide)⟩

theorem slot_path (k : ℕ) : R4Prefix.Path ((ready k).snoc (bare 2))
    (R5PointAnchor.code (R5TriProbe.child (k+1) 0)) := by
  have g := R5PointAnchor.gen (R5TriProbe.child (k+1) 0)
  have u := split k
  have z : R4Prefix.Path (one.snoc ((slot k).snoc 1 .nil)) _ :=
    (R4Prefix.head_bare (x:=H k) (R4Prefix.generated g u) (List.prefix_refl _)).trans u
  have v := z.head (show Raw.Step ((ready k).snoc (raiseColumn 1 1 (slot k))) _ from
    ⟨by simp,2,R5PointAnchor.copy_two (slot k)⟩)
  exact (R4Prefix.head_bare (c:=.nil) (p:=2) (x:=raise 1 1 (H k)) (R4Prefix.generated g v)
    (by exact List.prefix_refl _)).trans v

theorem outer_path (k : ℕ) : R4Prefix.Path ((ready k).snoc (row 1 (raise 2 1 (H k))))
    (R5PointAnchor.code (R5TriProbe.child (k+1) 0)) :=
  (slot_path k).head ⟨by simp,1,R5PointAnchor.bare_slot (slot k)⟩


theorem first_H (k : ℕ) : R4Lower.Starts (H k) 2 := by
  cases k with
  | zero => exact ⟨_,[],.nil,[],rfl,rfl⟩
  | succ k =>
    rw [R4Lower.Starts,H,Expr.columns,pile,TBMSY.Band.list_columns,LetterHeight.stack,
      List.replicate_succ,List.cons_append]
    exact ⟨_,_,.nil,[(2,.nil)],rfl,rfl⟩

theorem band_path (k n : ℕ) : R4Prefix.Path ((ready k).snoc (R5PointAnchor.band 1 (n+1)))
    (R5PointAnchor.code (R5TriProbe.child (k+1) 0)) := by
  have z := outer_path k
  have h := R4Prefix.generated (R5PointAnchor.gen _) z
  have g : R4Lower.Starts (raise 2 1 (H k)) 3 := (first_H k).move 2 1
  have e : R4Prefix.Path ((ready k).snoc (row 1 (.snoc .nil (bare 3)))) _ :=
    R4Prefix.Archive.atom h (.inside (R4Prefix.fragment g.cut))
  have r : Raw.fs ((ready k).snoc (row 1 (.snoc .nil (bare 3)))) n =
      some ((ready k).snoc (R5PointAnchor.band 1 (n+1))) := by
    have a := LetterHeight.special (ready k) .nil 0 .nil (n+1) (Nat.succ_pos _)
    have b : TBMS.Floor.refine .nil 1 (List.replicate (n+1) .nil) = R5PointAnchor.band 1 (n+1) := by
      apply column_eq
      simp [TBMS.Floor.refine_entries,R5PointAnchor.band_entries,Column.entries]
    rw [b] at a
    exact a
  exact (e.trans z).head ⟨by simp,n,r⟩

theorem jump_path (k : ℕ) : R4Prefix.Path ((ready k).snoc R5PointAnchor.duo)
    (R5PointAnchor.code (R5TriProbe.child (k+1) 0)) := band_path k 1

end
end R5Series.Ord
