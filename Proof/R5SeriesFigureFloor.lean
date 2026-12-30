import R5SeriesFigureOutside

/-! 同下标深度界的临界点。弱侧再走零下标会去掉整位，普通侧仍留下非空附高。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Series.Figure.Nest.Floor
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R node)
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open TBMS.Native (one)
open scoped Ordinal
variable {K j i : ℕ} {p : Data} {x z t : Cut} {y u v : GeneratedExpr}

noncomputable def ground (K : ℕ) := OmegaY.PTO.child (R5PointWeak.y (K+2)) 1

theorem raw (K : ℕ) : Power.root K = Figure.raw (ground K) (node (K+1)) :=
  Prod.ext (R5PointWeak.Seam.first (by omega : 1 ≤ K+2)).symm rfl

theorem size (K : ℕ) : (board (ground K)).n = 4 := by
  rw [board,code_n,len,ground,R5PointWeak.Seam.first (by omega : 1 ≤ K+2)];rfl

theorem peak (K : ℕ) : (board (ground K)).Peak 3 (bare 2 (K+2)) 2 := by
  rw [ground,native _ (y_size _) (py _ (by omega))]
  exact y_high (by omega : 1 ≤ K+2)

theorem local_one (K : ℕ) : wt 2 (board (OmegaY.PTO.child (ground K) 0)) = 1 := by
  rw [native _ (size K) (peak K),term_zero,
    wt_blank (by rw [take_n,size];rfl : ((board (ground K)).take 3).n = 2+1) le_rfl
      (fun h v => h.not_gt (lt v)),wt_empty (by rw [take_n];omega),Order.succ_eq_add_one,zero_add]

theorem live (k : ℕ) : R5PointAnchor.Live (code (node k)) := by
  rw [Ord.node_eq];exact ⟨_,_,_,_,rfl⟩

theorem predecessor (K : ℕ) : code (child (node (K+1)) 0) =
    KCheck.UnderK.Second.wrap (LetterHeight.pile 1 (K+1)) := by
  have a : child (node (K+1)) 0 = R5TriProbe.child (K+1) 0 := by
    apply Subtype.ext;apply Subtype.ext
    exact Option.some.inj ((R5PointAnchor.expand _ _).symm.trans (R5TriProbe.first _ _))
  rw [a,Ord.predecessor]

theorem one_exists (K : ℕ) : ∃ z : Cut, code z = one ∧ R z = 1 ∧ R z ≤ R (child (node (K+1)) 0) := by
  obtain ⟨z,e,t⟩ := R5PointAnchor.of_path (R4Prefix.columns (R5PointAnchor.gen (child (node (K+1)) 0))
    (y:=one) (by rw [predecessor];exact List.prefix_append _ _))
  refine ⟨z,e,?_,t⟩
  change code z = TBMS.Native.Expr.snoc .nil .nil at e
  rw [R5PointAnchor.rank_last e,R5PointAnchor.rank_nil (R5PointAnchor.drop _ e 0),
    Order.succ_eq_add_one,zero_add]

theorem lower (b : Last j p) (r : tierY p.1 = K) : (Power.root K).2 < p.2 := by
  rw [← Power.origin]
  exact ((Power.active _ _).less _).trans (Power.row_less b r _)

theorem socket (_a : Host K j y x) (z : Cut) (e : code z = one)
    (f : code t = Socket.out ((code x).columns.take j) (j-1) (code (child (node (K+1)) 0))) :
    Socket.out ((code x).columns.take j) (j-1) (code z) ≠ code t := by
  intro eq
  have h := congrArg (fun s : TBMS.Native.Expr => s.columns.length) eq
  change (Socket.out _ _ _).columns.length = (code t).columns.length at h
  rw [f,e,predecessor,Socket.out_cols,Socket.out_cols,Socket.run,Socket.run,
    List.length_append,List.length_append,List.length_map,List.length_map] at h
  have q := Nat.add_left_cancel h
  change 1 = 2 at q;contradiction

end R5Series.Figure.Nest.Floor
