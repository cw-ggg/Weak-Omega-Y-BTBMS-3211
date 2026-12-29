import R5HighLowGeometry
import R5HighLowSplice

/-! 在完整输出山图上逐块提取来源。保留列、内部列、端点分别用旧链、复制链与低边链。 -/
set_option autoImplicit false
namespace R5HighLow
open OmegaY Canonical Geometry Frame Expansion PTO WeakE
variable {F G : Frame} {D n : ℕ} {m : Mountain} {X Y : Segment}

private theorem from_edge {h : F.Ordered} {old : G.Ordered}
    {e : RealStoredEdge F} {a : RealStoredEdge G} {μ : ℕ → ℕ} {i : ℕ}
    (src : PTO.FromEdge h old (D+1) e a μ i)
    (path : Chain Y (shifted μ (charge old D a)) i (μ a.parent.1.val)) :
    Chain Y (charge h D e) e.lower.1.val e.parent.1.val := by
  rw [src.parent,src.child]
  have le := src.key
  rw [tail_succ,tail_succ] at le
  exact path.weaken (cost_mono src.same (le.trans_eq (funext (SourceEdges.map_key old D a μ))))

variable {front : List ℕ} {last : ℕ} {p : Preparation front last} {g : RootGeometry p}
  {hl : 1 < last} {ord : (Frame.ofMountain m).Ordered}

theorem all_blocks (cov : Covered D p.initial X) (dim : MountainKeyDimension p.initial (D+1))
    (cut : Slice D X Y front.length p.root.column n
      (cost (charge p.initial_valid.toOrdered D g.controlEdge)))
    (b : ℕ) (hb : b ≤ n) (eq : m = p.spliceMountain hl b)
    (h : (Frame.ofMountain m).Ordered) (e : RealStoredEdge (Frame.ofMountain m)) :
    Chain Y (charge h D e) e.lower.1.val e.parent.1.val := by
  have norm := build_normal_of_success p.initial_build
  induction b generalizing m with
  | zero =>
    rw [p.spliceMountain_zero] at eq
    subst m
    have hi : e.lower.1.val < p.initial.pop.size := e.lower.1.isLt
    rw [p.initial_pop_size] at hi
    exact (pop_path cov norm dim h e).2.copy fun i le => cut.keep i (le.trans_lt hi)
  | succ b ih =>
    subst m
    cases PTO.origin g hl dim b e with
    | kept a src =>
      apply from_edge src
      rw [shifted_id]
      exact ih (Nat.le_of_succ_le hb) rfl _ a
    | internal a src =>
      have hi : a.lower.1.val < p.initial.pop.size := a.lower.1.isLt
      rw [p.initial_pop_size] at hi
      obtain ⟨bd,path⟩ := pop_path cov norm dim p.initial_valid.pop.toOrdered a
      exact from_edge src (cut.copyPath (b := b+1) hb hi bd path)
    | endpoint a src =>
      have hp := (SourceEdges.lower_control g dim a).1
      have lt := higher norm dim a.val g.controlEdge
        (Fin.ext (a.property.1.trans g.lower_column.symm)) a.property.2
      have path := cov.paths p.initial_valid.toOrdered a.val
      rw [a.property.1] at path
      apply from_edge src
      rw [p.spliceMountain_size]
      exact cut.lowPath hb hp (bounded norm dim a.val) lt path

theorem positive_step (cov : Covered D p.initial X)
    (dim : MountainKeyDimension p.initial (D+1)) (pos : SourceEdges.Positive g hl (D+1) n m ord) :
    ∃ Y, Covered D m Y ∧ prior Y X := by
  have norm := build_normal_of_success p.initial_build
  have w := cov.width.trans (build_size p.initial_build)
  rw [List.length_append,List.length_singleton] at w
  have bd := bounded norm dim g.controlEdge
  have path := cov.paths p.initial_valid.toOrdered g.controlEdge
  rw [pos.cut] at bd
  rw [pos.cut,(SourceEdges.control g).1] at path
  obtain ⟨y,l,t⟩ := simulate_cut D cov.shape w p.root_before_last pos.copies (control_cost bd path)
  exact ⟨y,⟨t.shape,t.size.trans pos.width.symm,all_blocks cov dim t n le_rfl pos.diagram⟩,l⟩

def Models (D : ℕ) (s : Dynamics.GeneratedExpr) (X : Segment) : Prop :=
  Dynamics.KeyDimension s.val (D+1) ∧ Covered D (Dynamics.diagram s.val) X

theorem respond {s : Dynamics.GeneratedExpr} (a : Models D s X)
    (ne : s.val.val ≠ []) (n : ℕ) : ∃ Y, Models D (child s n) Y ∧ prior Y X := by
  obtain ⟨dim,cov⟩ := a
  have nextDim := Dynamics.next_key_dimension dim n
  suffices ∃ Y, Covered D (Dynamics.diagram (Dynamics.next s.val n)) Y ∧ prior Y X by
    obtain ⟨y,h,l⟩ := this
    exact ⟨y,⟨nextDim,h⟩,l⟩
  rcases SourceEdges.next_sources ne dim n with ⟨_,eq⟩ | ⟨_,_,_,p,_,_,eq,pos⟩
  · rw [eq]
    exact pop_step cov (Dynamics.diagram_normal _) dim (Dynamics.diagram_nonempty ne)
  · unfold Dynamics.KeyDimension at dim
    rw [eq] at cov dim
    exact positive_step cov dim pos
end R5HighLow
