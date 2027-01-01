import R5ZFeeForestGap
/-! 用实际压紧词表示普通尾。普通尾的非空、同值的恢复和严格比较不再另作假设。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {u v m f q d r n i j x y k w z : ℕ} {g h : Addr} {a b : Side}
    {γ β : Type}

def pack (u : ℕ) (a : Item) := entry (shrink u (ofLex a).1) ((ofLex a).2.map (shrink u))

def normal (u : ℕ) (W : Word) := W.map (List.map (pack u))

def weak (A : Table) (u i v : ℕ) := normal u (rows A i v)

theorem normal_move (W : Word) (u : ℕ) : normal u (moveWord 2 (u-2) W) = W := by
  have a (j : ℕ) : shrink u (push 2 (u-2) j) = j := by unfold push shrink;split_ifs <;> omega
  have b (h : Addr) : (h.map (push 2 (u-2))).map (shrink u) = h := by
    induction h with
    | sky => rfl
    | tip H k m ih => rw [Addr.map_tip,Addr.map_tip,a,ih]
  rw [normal,moveWord,List.map_map]
  refine map_self fun T _ => ?_
  rw [Function.comp_apply,List.map_map]
  refine map_self fun Z _ => ?_
  rw [Function.comp_apply,pack,moved,entry,entry,ofLex_toLex,a,b];rfl

theorem weak_pos (A : Table) (u : ℕ) (l : i < v) : (⊥ : Word) < weak A u i v := by
  rw [weak,rows_cons l];exact List.nil_lt_cons _ _

theorem Thin.thick (p : Thin A u i v) (s : Anchors A) (o : A.Ordered) (l : 2 ≤ q) (r : q ≤ u)
    (d : ℕ) : moveWord 2 (u+d-2) (weak A u i v) = run A q d i v := by
  rw [weak,normal,run,moveWord,moveWord,List.map_map]
  apply List.map_congr_left
  intro T t
  obtain ⟨x,e,rfl⟩ := List.mem_map.mp t
  obtain ⟨k,h⟩ := List.mem_range'_1.mp e
  have y : x < v := by omega
  rw [Function.comp_apply,List.map_map]
  apply List.map_congr_left
  intro a b
  rw [Function.comp_apply,moved,pack,entry,entry,ofLex_toLex,shrink_left l r (p.range k y b),
    p.row s o l r k y ((has _).mp b).bit];rfl

structure PiecesAt (γ β : Type) where
  core : ℕ → γ
  low : ℕ → β

def PiecesAt.parts (P : PiecesAt γ β) (A : Table) : Parts γ β Word := ⟨P.core,P.low,weak A⟩

variable {P : PiecesAt γ β} (c : Returns A) (s : Anchors A) (o : A.Ordered) (e : Inactive A)
include c s o e

theorem tail_order (P : PiecesAt γ β) (p : Request A q d a b) (n : a.u+a.d = b.u+b.d) :
    Tails A (P.parts A) a b := by
  have t : Site A a.m a.u a.v ∧ Site A b.m b.u b.v ∧ a.q ≤ a.u ∧ (b.q ≤ b.u ∨ b.d = 0) ∧
      2 ≤ a.q ∧ 2 ≤ b.q := by
    cases p with
    | peer l f =>
      have y := c.place s o l
      have := y.base.trans y.before.le
      simp only [here,shiftSide] at *
      exact ⟨l,l,this,.inr (by omega),le_rfl,by omega⟩
    | back l h t r =>
      have y := c.place s o l
      have f := y.base.trans y.before.le
      exact ⟨h,l,le_trans f (Nat.le_add_right _ _),.inl r,le_rfl,y.base.trans t⟩
    | forth l h t f =>
      have y := c.place s o l
      exact ⟨l,h,f.trans y.before.le,.inr rfl,t,le_rfl⟩
  obtain ⟨p1,p2,l,h,a0,b0⟩ := t
  refine ⟨fun ⦃_⦄ _ z _ => weak_pos A _ z,?_⟩
  intro i x i0 i1 x0 x1 _ r t cmp
  have y := (c.marked s o e p1).thin o i0 i1 r
  have w := (c.marked s o e p2).thin o x0 x1 t
  have b1 : moveWord 2 (b.u+b.d-2) (weak A b.u x b.v) = b.raw A x b.v := by
    rcases h with h|h
    · exact w.thick s o b0 h b.d
    have z := w.thick s o (le_refl 2) ((c.place s o p2).base.trans (c.place s o p2).before.le) 0
    rw [Side.raw,h,run_zero]
    rwa [run_zero] at z
  unfold Side.raw at cmp b1 ⊢
  rw [← y.thick s o a0 l a.d,← b1,n] at cmp ⊢
  have k : StrictMono (moveWord 2 (b.u+b.d-2)) := map_strict (map_strict (moved_strict _ _))
  exact (k.le_iff_le.mp cmp).lt_or_eq.imp_right (fun h => ⟨h,congrArg _ h⟩)
end
end R5Z.Fee.Pieces.Forest
