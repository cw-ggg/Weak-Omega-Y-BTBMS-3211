import R5HighLowBareSlice

/-! 无尾键时以系数减一为物理头的零基序号。 -/
set_option autoImplicit false
namespace R5HighLow.Bare
open OmegaY Canonical Geometry Frame Expansion PTO
open TBMSY.BTBMS.NER Relation
variable {F : Frame} {m : Mountain} {X Y : Rows} {q r : List ℕ} {n : ℕ}

def level (e : RealStoredEdge F) := band 0 e - 1

theorem level_lt (h : F.Normal) (s : Supported F 0) (e f : RealStoredEdge F)
    (col : e.lower.1 = f.lower.1) (idx : e.lower.2.val < f.lower.2.val) : level e < level f := by
  have l : band 0 e < band 0 f := by
    rcases PTO.strict h s e f col idx (fun c => c.val) (fun _ _ l => l) with a | ⟨_,a⟩
    · exact a
    · obtain ⟨i,_⟩ := a; exact Fin.elim0 i
  have pos : 1 ≤ band 0 e := by
    have a := Row.coeff_le_of_le_of_jump_le (one_le_height h.toOrdered e.lower_real)
      (show Row.jump 1 (F.height e.lower) ≤ 0+1 from Row.jump_le_iff.mpr fun i hi => by
        rw [s e.lower _ hi]; exact Row.coeff_ofList_above [1] i hi)
    exact a
  unfold level; omega

structure Match (m : Mountain) (X : Rows) : Prop where
  good : Good X
  width : X.length = m.size
  paths : ∀ e : RealStoredEdge (Frame.ofMountain m), Trail X (level e) e.lower.1.val e.parent.1.val

theorem prefix_paths (a : Match m (X ++ [r])) (e : RealStoredEdge (Frame.ofMountain m.pop)) :
    Trail X (level e) e.lower.1.val e.parent.1.val := by
  let f := PreservesColumns.pop_prefix m
  have h := a.paths (f.storedEdge e)
  simp only [level,band,PreservesColumns.storedEdge,f.mapNode_height,f.mapNode_column] at h
  apply keep h a.good
  have l : e.lower.1.val < m.pop.size := e.lower.1.isLt
  rw [Array.size_pop,← a.width,List.length_append,List.length_singleton,Nat.add_sub_cancel] at l
  exact l

variable {front : List ℕ} {last : ℕ} {p : Preparation front last} {g : RootGeometry p}
  {hl : 1 < last} {ord : (Frame.ofMountain m).Ordered}

theorem all_blocks (a : Match p.initial (X ++ [r])) (dim : MountainKeyDimension p.initial 0)
    (t : Cut X Y q front.length p.root.column n) (good : Good (X ++ [q ++ [p.root.column]]))
    (pre : q <+: r) (len : q.length = level g.controlEdge)
    (b : ℕ) (hb : b ≤ n) (eq : m = p.spliceMountain hl b)
    (e : RealStoredEdge (Frame.ofMountain m)) :
    Trail Y (level e) e.lower.1.val e.parent.1.val := by
  have norm := build_normal_of_success p.initial_build
  induction b generalizing m with
  | zero =>
    rw [p.spliceMountain_zero] at eq
    subst m
    have hi : e.lower.1.val < p.initial.pop.size := e.lower.1.isLt
    rw [p.initial_pop_size] at hi
    have v := transport t good (b:=0) (Nat.zero_le _) hi (prefix_paths a e)
    rw [WeakE.Cover.slide_zero] at v
    exact v
  | succ b ih =>
    subst m
    cases PTO.origin g hl dim b e with
    | kept z src =>
      rw [src.parent,src.child,level,src.same]
      exact ih (Nat.le_of_succ_le hb) rfl z
    | internal z src =>
      have hi : z.lower.1.val < p.initial.pop.size := z.lower.1.isLt
      rw [p.initial_pop_size] at hi
      rw [src.parent,src.child,level,src.same]
      exact transport t good (b:=b+1) hb hi (prefix_paths a z)
    | endpoint z src =>
      have low := level_lt norm dim z.val g.controlEdge
        (Fin.ext (z.property.1.trans g.lower_column.symm)) z.property.2
      have path := a.paths z.val
      rw [z.property.1] at path
      rw [src.parent,src.child,level,src.same,p.spliceMountain_size]
      exact endpoint t good hb a.good pre (low.trans_eq len.symm) path
        ((rawParent_column_lt norm.toOrdered z.val.parent_eq).trans_eq z.property.1)

theorem positive (a : Match p.initial (X ++ [r])) (dim : MountainKeyDimension p.initial 0)
    (pos : SourceEdges.Positive g hl 0 n m ord) :
    ∃ Y, Match m Y ∧ TransGen Raw.Step (tree Y) (tree (X ++ [r])) := by
  have w := a.width.trans (build_size p.initial_build)
  simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at w
  have path := a.paths g.controlEdge
  rw [pos.cut,(SourceEdges.control g).1] at path
  obtain ⟨q,pre,len,h⟩ := prepare a.good w p.root_before_last path
  obtain ⟨Y,step,t⟩ := build q w p.root_before_last n
  have down := TransGen.head' step h
  exact ⟨Y,⟨R4Prefix.generated a.good down.to_reflTransGen,t.size.trans pos.width.symm,
    all_blocks a dim t (R4Prefix.generated a.good h) pre len n le_rfl pos.diagram⟩,down⟩

theorem pop (a : Match m (X ++ [r])) :
    Match m.pop X ∧ TransGen Raw.Step (tree X) (tree (X ++ [r])) := by
  refine ⟨⟨drop_last a.good,?_,prefix_paths a⟩,?_⟩
  · rw [Array.size_pop,← a.width,List.length_append,List.length_singleton,Nat.add_sub_cancel]
  have t := R4Prefix.columns (y:=tree X) a.good (by rw [columns,columns,List.map_append]; simp)
  apply (reflTransGen_iff_eq_or_transGen.mp t).resolve_left
  intro h
  have l := congrArg (fun z => z.columns.length) h
  simp [columns] at l

def Model (s : Dynamics.GeneratedExpr) (X : Rows) : Prop :=
  Dynamics.KeyDimension s.val 0 ∧ Match (Dynamics.diagram s.val) X

theorem respond {s : Dynamics.GeneratedExpr} (a : Model s X) (ne : s.val.val ≠ []) (n : ℕ) :
    ∃ Y, Model (child s n) Y ∧ TransGen Raw.Step (tree Y) (tree X) := by
  obtain ⟨dim,cov⟩ := a
  have nextDim := Dynamics.next_key_dimension dim n
  suffices ∃ Y, Match (Dynamics.diagram (Dynamics.next s.val n)) Y ∧
      TransGen Raw.Step (tree Y) (tree X) by
    obtain ⟨y,h,l⟩ := this
    exact ⟨y,⟨nextDim,h⟩,l⟩
  rcases List.eq_nil_or_concat X with eq|⟨B,r,rfl⟩
  · have l := (Dynamics.diagram_nonempty ne).trans_eq cov.width.symm
    simp [eq] at l
  rw [List.concat_eq_append] at cov ⊢
  rcases SourceEdges.next_sources ne dim n with ⟨_,eq⟩ | ⟨_,_,_,p,_,_,eq,pos⟩
  · rw [eq]
    exact ⟨B,pop cov⟩
  · unfold Dynamics.KeyDimension at dim
    rw [eq] at cov dim
    exact positive cov dim pos
end R5HighLow.Bare
