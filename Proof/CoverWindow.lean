import CoverCut
import OneYTruth.OmegaPTO.StaticSeed

/-! Connect the executable weak-magma edges to ordinary outer rows. -/
set_option autoImplicit false
namespace WeakE.Cover
open OmegaY Canonical Geometry Frame Expansion SourceEdges PTO

variable {D n : Nat} {X Y : Segment} {m : Mountain}

/-- Largest possible two-column seed key. -/
def cap (D : Nat) : Key D := toLex fun i => if i = 0 then ↑(0 : Nat) else ⊤

theorem seed_dimension (D : Nat) : Dynamics.KeyDimension (root D).val D := by
  obtain ⟨p⟩ := preparation_total [] (D+3) (by simp) (by omega)
  have eq : Dynamics.diagram (root D).val = p.reduced :=
    Except.ok.inj ((Dynamics.diagram_build _).symm.trans p.reduced_build)
  unfold Dynamics.KeyDimension
  rw [eq]
  exact fun u => (reduced_seed_small p u).1.1

theorem seed_size (D : Nat) : (Dynamics.diagram (root D).val).size = 2 :=
  build_size (Dynamics.diagram_build _)

theorem seed_edge (D : Nat) (e : RealStoredEdge (Frame.ofMountain (Dynamics.diagram (root D).val))) :
    e.lower.1.val = 1 ∧ e.parent.1.val = 0 ∧
    key (Dynamics.diagram_normal _).toOrdered D e ≤ cap D := by
  obtain ⟨l,f,bd⟩ := key_bounds (Dynamics.diagram_normal _) (seed_dimension D) e
  have small : e.lower.1.val < (Dynamics.diagram (root D).val).size := e.lower.1.isLt
  rw [seed_size] at small
  refine ⟨by omega, by omega, ?_⟩
  apply Pi.toLex_monotone
  intro i
  by_cases hi : i = 0
  · subst i
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp f
    have := bd 0 v hv.symm
    change key _ D e 0 ≤ (↑(0 : Nat) : WithTop Nat)
    rw [← hv]
    exact WithTop.coe_le_coe.mpr (by omega)
  · simp [hi]

structure Covers (D : Nat) (m : Mountain) (X : Segment) : Prop where
  shape : Shape X
  width : X.val.columns.length = m.size
  paths : ∀ (h : (Frame.ofMountain m).Ordered) (e : RealStoredEdge (Frame.ofMountain m)),
    Reach X (key h D e) e.lower.1.val e.parent.1.val

/-- A single star head has price strictly above every seed edge. -/
def star (D : Nat) : Letter := ↑(toLex (D, (⊤ : WithTop Nat)))

theorem cap_lt_star (D : Nat) : code (cap D) < [star D] := by
  rw [code, List.ofFn_succ, List.cons_lt_cons_iff]
  exact .inl (WithBot.coe_lt_coe.mpr (Prod.Lex.right D (WithTop.coe_lt_top (0 : Nat))))

theorem cap_bounded (D : Nat) : Bounded (cap D) 0 := by
  refine ⟨WithTop.coe_ne_top, ?_⟩
  intro i v eq
  by_cases h : i = 0
  · subst i
    have ev : 0 = v := WithTop.coe_injective eq
    exact ev.ge
  · simp [cap,h] at eq

private theorem layer_rows (D : Nat) :
    (layer D).val.columns = [.nil, TBMS.Native.Column.snoc .nil 1 (height 1 (star D))] := by
  have eq : Fheight D = height 1 (star D) := by
    rw [Fheight, star, height_pos, List.replicate_succ']
    unfold TBMS.Native.Expr.ofColumns
    rw [List.foldl_append]
    rfl
  change [_, TBMS.Native.Column.snoc .nil 1 (Fheight D)] = _
  rw [eq]

theorem layer_shape (D : Nat) : Shape (layer D) := by
  intro i c h
  rw [layer_rows] at h
  cases i with
  | zero =>
    have e : TBMS.Native.Column.nil = c := Option.some.inj h
    subst c
    exact ⟨⟨[],.nil⟩,fun h => (Nat.lt_irrefl _ h).elim⟩
  | succ i =>
    cases i with
    | zero =>
      have e : TBMS.Native.Column.snoc .nil 1 (height 1 (star D)) = c := Option.some.inj h
      subst c
      exact ⟨⟨_,Reads.add .nil (p := 0) (a := star D) (by decide) (fun _ => rfl) (Or.inl rfl)⟩,
        by simp⟩
    | succ i => simp at h

theorem layer_head (D : Nat) : Head (layer D) 1 0 [star D] := by
  refine ⟨by decide, TBMS.Native.Column.snoc .nil 1 (height 1 (star D)), .nil, [], star D,
    ?_, .nil, Or.inl rfl, List.prefix_refl _, le_rfl⟩
  rw [layer_rows]; rfl

/-- Use the same ordinary cut once with `c=0, n=1` at `F[D]`. No separate
    assumption for an initial witness below the layer is needed. -/
theorem seed_start (mk : MakeCut D) :
    ∃ X, prior X (layer D) ∧ Covers D (Dynamics.diagram (root D).val) X := by
  have ctrl : Control (layer D) 1 0 [star D] := by
    refine ⟨List.pairwise_singleton _ _, ?_, by simp, .single (layer_head D)⟩
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact ⟨WithBot.coe_ne_bot,Or.inl rfl⟩
  obtain ⟨x,l,h⟩ := mk (layer D) 1 0 1 _ (layer_shape D) (by rw [layer_rows]; rfl)
    (by decide) (by decide) ctrl
  have capPath : Reach (layer D) (cap D) 1 0 := by
    obtain ⟨hp,c,s,w,a,e,r,v,f,b⟩ := layer_head D
    exact .one ⟨hp,c,s,w,a,e,r,v,f,(cap_lt_star D).le.trans b⟩
  have path := h.lowPath (b := 0) (by decide) le_rfl (cap_bounded D) (cap_lt_star D) capPath
  rw [slide_zero, rename_id] at path
  refine ⟨x,l,h.shape,h.size.trans (seed_size D).symm,?_⟩
  intro _ e
  obtain ⟨hc,hp,b⟩ := seed_edge D e
  rw [hc,hp]
  exact path.weaken b

private theorem oldPop (cov : Covers D m X) (norm : (Frame.ofMountain m).Normal)
    (dim : MountainKeyDimension m D) (h : (Frame.ofMountain m.pop).Ordered)
    (a : RealStoredEdge (Frame.ofMountain m.pop)) :
    Bounded (key h D a) a.parent.1.val ∧ Reach X (key h D a) a.lower.1.val a.parent.1.val := by
  let f := PreservesColumns.pop_prefix m
  have eq : key norm.toOrdered D (f.storedEdge a) = key h D a :=
    f.storedEdge_key_eval h norm.toOrdered a D (fun c => c.val)
  have path := cov.paths norm.toOrdered (f.storedEdge a)
  have bd : Bounded (key norm.toOrdered D (f.storedEdge a)) (f.storedEdge a).parent.1.val :=
    (key_bounds norm dim (f.storedEdge a)).2
  have ep : (f.storedEdge a).parent.1.val = a.parent.1.val := f.mapNode_column _
  have ec : (f.storedEdge a).lower.1.val = a.lower.1.val := f.mapNode_column _
  rw [eq,ep] at bd
  rw [eq,ep,ec] at path
  exact ⟨bd,path⟩

theorem pop (cov : Covers D m X) (norm : (Frame.ofMountain m).Normal)
    (dim : MountainKeyDimension m D) (ne : 0 < m.size) :
    ∃ Y, Covers D m.pop Y ∧ prior Y X := by
  obtain ⟨y,l,s,w,k⟩ := delete cov.shape (ne.trans_eq cov.width.symm)
  have len : y.val.columns.length = m.pop.size := by rw [w,cov.width,Array.size_pop]
  refine ⟨y,⟨s,len,?_⟩,l⟩
  intro h e
  have hi : e.lower.1.val < m.pop.size := e.lower.1.isLt
  exact (oldPop cov norm dim h e).2.copy fun i le => k i ((le.trans_lt hi).trans_eq len.symm)

private theorem fromEdge {F G : Frame} {h : F.Ordered} {old : G.Ordered}
    {e : RealStoredEdge F} {a : RealStoredEdge G} {μ : Nat → Nat} {i : Nat}
    (src : SourceEdges.FromEdge h old D e a μ i) (path : Reach Y (rename μ (key old D a)) i (μ a.parent.1.val)) :
    Reach Y (key h D e) e.lower.1.val e.parent.1.val := by
  rw [src.parent,src.child]
  exact path.weaken (src.bound.trans_eq (funext (map_key old D a μ)))

variable {front : List Nat} {last : Nat} {p : Preparation front last} {g : RootGeometry p}
  {hl : 1 < last} {ord : (Frame.ofMountain m).Ordered}

/-- All real output edges, using only the local ordinary head conditions. -/
theorem positive (cov : Covers D p.initial X) (dim : MountainKeyDimension p.initial D)
    (pos : Positive g hl D n m ord)
    (cut : Cut D X Y front.length p.root.column n (code (key p.initial_valid.toOrdered D g.controlEdge))) :
    Covers D m Y := by
  have norm := build_normal_of_success p.initial_build
  refine ⟨cut.shape,cut.size.trans pos.width.symm,?_⟩
  intro _ e
  cases pos.edges e with
  | kept a hp hc same =>
    have hi : a.lower.1.val < p.initial.pop.size := a.lower.1.isLt
    rw [p.initial_pop_size] at hi
    rw [hp,hc,same]
    exact (oldPop cov norm dim _ a).2.copy fun i le => cut.keep i (le.trans_lt hi)
  | internal b hb a _ src =>
    have hi : a.lower.1.val < p.initial.pop.size := a.lower.1.isLt
    rw [p.initial_pop_size] at hi
    obtain ⟨bd,path⟩ := oldPop cov norm dim p.initial_valid.pop.toOrdered a
    exact fromEdge src (cut.copyPath (b := b+1) hb hi bd path)
  | endpoint b hb a src =>
    obtain ⟨hp,lt⟩ := pos.lower a
    have path := cov.paths p.initial_valid.toOrdered a.val
    rw [a.property.1] at path
    exact fromEdge src (cut.lowPath hb hp (key_bounds norm dim a.val).2 (code_strict lt) path)

theorem positive_step (mk : MakeCut D) (cov : Covers D p.initial X)
    (dim : MountainKeyDimension p.initial D) (pos : Positive g hl D n m ord) :
    ∃ Y, Covers D m Y ∧ prior Y X := by
  have norm := build_normal_of_success p.initial_build
  have w := cov.width.trans (build_size p.initial_build)
  rw [List.length_append,List.length_singleton] at w
  have bd : Bounded (key p.initial_valid.toOrdered D g.controlEdge) g.controlEdge.parent.1.val :=
    (key_bounds norm dim g.controlEdge).2
  have path := cov.paths p.initial_valid.toOrdered g.controlEdge
  rw [pos.cut] at bd
  rw [pos.cut,(control g).1] at path
  obtain ⟨y,l,h⟩ := mk X _ _ _ _ cov.shape w p.root_before_last pos.copies (control_code bd path)
  exact ⟨y,positive cov dim pos h,l⟩

def Label (D : Nat) (s : Dynamics.GeneratedExpr) (X : Segment) : Prop :=
  Dynamics.KeyDimension s.val D ∧ Covers D (Dynamics.diagram s.val) X

theorem lower (mk : MakeCut D) {s : Dynamics.GeneratedExpr} (a : Label D s X)
    (ne : s.val.val ≠ []) (n : Nat) : ∃ Y, Label D (child s n) Y ∧ prior Y X := by
  obtain ⟨dim,cov⟩ := a
  have nextDim := Dynamics.next_key_dimension dim n
  suffices ∃ Y, Covers D (Dynamics.diagram (Dynamics.next s.val n)) Y ∧ prior Y X by
    obtain ⟨y,h,l⟩ := this
    exact ⟨y,⟨nextDim,h⟩,l⟩
  rcases next_sources ne dim n with ⟨_,eq⟩ | ⟨_,_,_,p,_,_,eq,pos⟩
  · rw [eq]
    exact pop cov (Dynamics.diagram_normal _) dim (Dynamics.diagram_nonempty ne)
  · unfold Dynamics.KeyDimension at dim
    rw [eq] at cov dim
    exact positive_step mk cov dim pos

def simulation (mk : MakeCut D) : Simulation D where
  label := Label D
  lower := lower mk
  seedBelow := by
    obtain ⟨x,l,c⟩ := seed_start mk
    exact ⟨x,l,seed_dimension D,c⟩

theorem window [IsWellOrder Segment prior]
    (ordinary : ∀ D : Nat, 0 < D → MakeCut D) :
    omegaType ≤ rank stack ∧ rank stack < rank first ∧ rank first < rank topPoint := by
  apply weak_window
  intro d hd
  exact ⟨simulation (ordinary d hd)⟩

#print axioms seed_dimension
#print axioms seed_size
#print axioms seed_edge
#print axioms cap_bounded
#print axioms cap_lt_star
#print axioms layer_shape
#print axioms layer_head
#print axioms seed_start
#print axioms pop
#print axioms positive
#print axioms positive_step
#print axioms lower
#print axioms simulation
#print axioms window
end WeakE.Cover
