import R5SeriesFigurePower

/-! 普通前缀加根单头，弱词前缀加一段仿射平移。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Series.Figure.Nest.Power
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child Ready bare)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
open scoped Ordinal
open Affine (num num_take)
open TBMSY.BTBMS.NER.Raw
noncomputable section
variable {K j m n : ℕ} {x z t : Cut} {y u v : GeneratedExpr} {p q : Data}

structure Bar (K j : ℕ) (y : GeneratedExpr) (x : Cut) : Prop where
  wide : 2 ≤ j
  size : (board y).n = j+2+1
  level : Level K (board y) x
  mark : (board y).Peak (j+2) Grid.H 2
  down : ∀ {h i}, 2 ≤ i → (mark.down h i (j+2) ↔ h = G ∧ i = 2)
  col : code x = (code (child x 0)).snoc R5PointAnchor.duo
  count : (code (child x 0)).columns.length = j
  ready : Ready (code (child x 0)).columns
  equal : ∀ n, wt 2 (term mark n) = R (child x n)
  step : ∀ n, code (child x (n+1)) = Socket.out (code (child x 0)).columns 0 (code (child x n))

theorem bar (K m : ℕ) : Bar K (2+m) (wrow (K+1) m) (orow (K+1) m) := by
  obtain ⟨u,t,e,l⟩ := row_matched K m
  rw [raw_row] at e
  obtain ⟨rfl,rfl⟩ := raw_inj e
  have a : 2+m+2 = 4+m := by omega
  refine ⟨by omega,by rw [a,row_size],l,by rw [a];exact rep_peak _ _,?_,(end_col _ _).1,
    low_len _ _,(end_col _ _).2,?_,next_code _ _⟩
  · intro h i b
    generalize 2+m+2 = d at a ⊢
    subst d;exact rep_down _ _ b
  intro n
  generalize 2+m+2 = d at a ⊢
  subst d;exact next_local K m n

namespace Bar

theorem front (b : Bar K j y x) : (code x).columns.take j = (code (child x 0)).columns := by
  rw [b.col,TBMS.Native.Expr.columns,List.take_append_of_le_length b.count.ge,List.take_of_length_le b.count.le]

theorem code_join (b : Bar K j y x) (r : Ready (code z).columns) :
    R4Validity.enc (join j (raw y x) (raw v z)).2 = Socket.out (code (child x 0)).columns 0 (code z) := by
  apply Scope.cols_inj
  have f : (R4Validity.enc (BTBMS.Scan.shift 0 j z.val.val)).columns =
      (code z).columns.map (raiseColumn 1 j) := by
    rw [← R4Validity.raise_enc,raised_columns];rfl
  rw [Socket.out_cols,Socket.run,Socket.full r,b.count,← b.front,join,raw,raw,
    R4Validity.columns,BTBMS.Tree.cols,List.map_append,List.map_cons,List.map_take,List.map_tail,
    ← R4Validity.columns,← R4Validity.columns,f,← List.map_tail]
  simp only [R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty];rfl

theorem rank (b : Bar K j y x) (f : code t = Socket.out (code (child x 0)).columns 0 (code z)) :
    R t = R (child x 0) * ω ^ R z := by
  obtain ⟨h,_,e,_⟩ := b.ready
  apply R5PointAnchor.rank_power (u:=R5PointAnchor.hook _ h) e rfl rfl
  apply Scope.cols_inj
  rw [f,Socket.out_cols,Socket.run,Socket.real_ports h,R5PointAnchor.join,TBMS.Native.Expr.columns_append,
    R5PointAnchor.Move.cols];rfl

theorem clear (b : Bar K j y x) (r : Ready (code z).columns)
    (f : code t = Socket.out (code (child x 0)).columns 0 (code z)) : Ready (code t).columns := by
  rw [f,Socket.out_cols,Socket.run,Socket.full r]
  apply b.ready.more
  obtain ⟨_,cs,e,h⟩ := r
  rw [e,List.tail_cons]
  intro c a
  rcases List.mem_cons.mp a with rfl|m
  · exact R5PointAnchor.clear_bare (by decide)
  obtain ⟨d,k,rfl⟩ := List.mem_map.mp m
  exact (h d k).shift _

theorem cross (b : Bar K j y x) : Cross (board y) 2 1 :=
  fun ⦃_ _ _⦄ u v w => ⟨((b.level.attached (Nat.zero_le _) u v (bound w)).mp w).1,by decide⟩

end Bar
end
end R5Series.Figure.Nest.Power
