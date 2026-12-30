import R5SeriesFigureAnchorSlot

/-! 只将指标最外层空列改为同一个单头，附高与其余父号一并平移。 -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace R5Series.Figure.Gate
open R5WReselectReview (Cut)
open R5PointAnchor (free code bare)
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw TBMSY.BTBMS.NER.Raw.Scope
open BTBMS (Forest)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
variable {K j r : ℕ} {x z : Cut} {y : GeneratedExpr} {p q : Data}

def fill (r : ℕ) (c : R4Validity.Col) : R4Validity.Col := if c = [] then [(r,.empty)] else c

def placeB (j r : ℕ) (x z : Forest) : Forest :=
  .node (x.cols.take j ++ (BTBMS.Scan.shift 0 j z).cols.map (fill r))

def pack (j r : ℕ) (p q : Data) : Data := (Affine.step j p.1 q.1,placeB j r p.2 q.2)

noncomputable section

def repl (r : ℕ) (c : Column) := if c = .nil then bare (r+1) else c

theorem filled (c : R4Validity.Col) (r : ℕ) :
    R4Validity.col (fill r c) = repl r (R4Validity.col c) := by
  cases c with
  | nil => simp [fill,repl,R4Validity.col,R4Validity.cell,R4Validity.enc_empty];rfl
  | cons a l =>
    have z : R4Validity.col (a::l) ≠ .nil := by
      intro e;have h := congrArg Column.entries e;simp [R4Validity.entries] at h;contradiction
    simp only [fill,List.cons_ne_nil,↓reduceIte,repl,z]

theorem moved (z : Cut) (j r : ℕ) : (code z).columns.map (Socket.port r j) =
    ((R4Validity.enc (BTBMS.Scan.shift 0 j z.val.val)).columns.map (repl r)) := by
  rw [← R4Validity.raise_enc,← R5PointAnchor.free_enc, R5PointAnchor.Move.cols,List.map_map]
  apply List.map_congr_left
  intro c e
  have g := Exit.ok_good (generated_ok (R5PointAnchor.gen z)) c e
  cases c with
  | nil => rw [Socket.port_nil];rfl
  | snoc c v h =>
    have w : (free j).column (c.snoc v h) ≠ .nil := by simp [R5PointAnchor.Move.column]
    rw [Function.comp_apply,repl,if_neg w,Socket.port,if_neg (by simp)]
    change (Exit.mk j).cells (c.snoc v h) = (free j).cells (c.snoc v h)
    apply column_eq;rw [Exit.ents,R5PointAnchor.Move.ents]
    apply List.map_congr_left
    intro a t
    rw [Exit.cell,R5PointAnchor.Move.cell,Exit.inside _ (g a t)];rfl

theorem place_code (a : Anchor K j r y x) (z : Cut) :
    R4Validity.enc (placeB j r x.val.val z.val.val) = Socket.out ((code x).columns.take j) r (code z) := by
  apply cols_inj
  rw [Socket.out_cols,Socket.run,a.count,moved,placeB,R4Validity.columns,BTBMS.Tree.cols,
    List.map_append,List.map_take,← R4Validity.columns,R4Validity.columns (BTBMS.Scan.shift 0 j z.val.val),List.map_map,List.map_map]
  exact congrArg (((code x).columns.take j) ++ ·) (List.map_congr_left (fun c _ => filled c r))

end
end R5Series.Figure.Gate
