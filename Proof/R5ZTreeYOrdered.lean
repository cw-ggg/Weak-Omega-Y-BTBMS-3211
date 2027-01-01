import R5ZTreeYOrder
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZTreeY
open R5Z.Letter hiding Stop
open R5Z R5Z.Cantor R5ZZoneYRun R5ZYZone
variable {d e h k u v w x y : Word} {ds es : Blocks} {s t : Tree} {n : ℕ}

def LettersOK (ds : Blocks) := ∀ d ∈ ds, Internal d

theorem shorter (a : Internal d) : (parts d).1.flatten.length < d.length := by
  have z := (R5ZTreeY.decompose a).2.2.2
  have l := congrArg List.length z
  obtain ⟨_,e,_⟩ := (tree_head a).2
  rw [e,raw_eq,List.length_append,List.length_cons,List.length_append,List.length_map] at l;omega

theorem exists_graph (a : LettersOK ds) (b : Point v) : ∃ t, Graph ds v t := by
  generalize e : ds.flatten.length = n
  induction n using Nat.strongRecOn generalizing ds v with
  | ind n ih =>
    cases ds with
    | nil => exact ⟨_,.tail b⟩
    | cons d ds =>
      rw [List.flatten_cons,List.length_append] at e
      have i := a d List.mem_cons_self
      obtain ⟨h,_,p,r⟩ := R5ZTreeY.decompose i
      obtain ⟨s,g⟩ := ih _ ((shorter i).trans_le (by omega)) (fun c u => ((children i).2 c u).1) p rfl
      have m : 0 < d.length := by obtain ⟨_,z,_⟩ := i.1;rw [z];simp
      obtain ⟨t,k⟩ := ih ds.flatten.length (by omega) (ds:=ds) (fun c u => a c (.tail _ u)) b rfl
      rw [r];exact ⟨_,.node h g k⟩

theorem graph (a : LettersOK ds) (b : Point v) : Graph ds v (forest ds v) := by
  obtain ⟨_,g⟩ := exists_graph a b
  rw [g.exec];exact g

theorem forest_iff (a : LettersOK ds) (b : Point v) : forest ds v = t ↔ Graph ds v t :=
  ⟨fun h => h ▸ graph a b,Graph.exec⟩

theorem Graph.ordered (g : Graph ds v t) (a : LettersOK ds) (b : Sorted ds) :
    Named.Ordered t ∧ ∀ x, (∀ d ∈ ds, treeHead d ≤ x) → ∀ y ∈ Named.heads t, y ≤ x := by
  induction g with
  | tail => exact ⟨.tail _,fun _ _ _ m => (List.not_mem_nil m).elim⟩
  | @node h es u s ds v t hh g r l k =>
    have i := a _ List.mem_cons_self
    obtain ⟨_,hr,pr⟩ := joined hh.2 g.data.1 g.data.2.1
    have cs := children i
    rw [pr] at cs
    obtain ⟨o,m⟩ := l (fun d y => (cs.2 d y).1) cs.1
    obtain ⟨f,j⟩ := List.pairwise_cons.mp b
    obtain ⟨p,z⟩ := k (fun c u => a c (.tail _ u)) j
    have q := m h (fun d y => (mono_head (cs.2 d y).1 i (cs.2 d y).2.le).trans_eq hr)
    refine ⟨.node o p q (g.next r hh (fun e y => le_of_not_gt (f e y))),?_⟩
    intro x w
    have u := w _ List.mem_cons_self;rw [hr] at u
    exact List.forall_mem_cons.mpr ⟨u,List.forall_mem_append.mpr ⟨fun _ y => (q _ y).trans u,
      z _ (fun _ y => w _ (.tail _ y))⟩⟩

theorem admissible (a : LettersOK ds) (b : Point v) (k : Sorted ds) :
    Named.Admissible Y (ds.flatten.length+1) [forest ds v] := by
  have g := graph a b
  refine ⟨⟨List.forall_mem_singleton.mpr g.data.2.2.2.2,?_⟩,
    List.forall_mem_singleton.mpr (g.ordered a k).1⟩
  rw [List.flatMap_singleton];exact g.data.2.2.1

theorem single (i : Internal d) : Graph [d] [] (tree d) :=
  graph (List.forall_mem_singleton.mpr i) zero

theorem tree_eq (i : Internal d) : tree d =
    .node (treeHead d) (forest (parts d).1 (parts d).2) (.tail []) := by
  obtain ⟨h,_,a,r⟩ := R5ZTreeY.decompose i
  have g := graph (ds:=(parts d).1) (fun e m => ((children i).2 e m).1) a
  have z := (Graph.node h g (.tail zero)).exec
  rw [←r] at z;exact z

theorem tree_order (i : Internal d) (j : Internal e) : Named.Before (tree d) (tree e) ↔ d < e := by
  rw [(single i).order (single j),raw_cons,raw_cons,show raw [] [] = [] from rfl,
    List.append_nil,List.append_nil,R5Z.Thin.lex_shift]

theorem tree_data (i : Internal d) :
    Named.Admissible Y (d.length+1) [tree d] ∧ pack (d.length+1) (tree d) = d ∧
    (∀ h ∈ Named.heads (tree d), RealHead h ∧ h ≤ treeHead d) := by
  have a : LettersOK [d] := List.forall_mem_singleton.mpr i
  have s : Sorted [d] := List.pairwise_singleton _ _
  have k := admissible a zero s
  simp only [List.flatten_singleton] at k
  have g := single i
  refine ⟨k,?_,fun h m => ⟨g.data.2.2.2.1 h m,(g.ordered a s).2 _
    (List.forall_mem_singleton.mpr le_rfl) h m⟩⟩
  rw [pack,g.write (k.depth _ List.mem_cons_self)];rfl

theorem tree_iff (i : Internal d) : tree d = t ↔ Graph [d] [] t :=
  forest_iff (List.forall_mem_singleton.mpr i) zero

theorem pack_iff (i : Internal d) (b : Named.height (tree d) ≤ n) :
    pack n (tree d) = e ↔ Graph [e] [] (tree d) := by
  rw [←(single i).both b,pack,(single i).write b];simp [List.headD]

theorem native_tree (i : R5ZYFirst.Native d) :
    Named.Admissible Y (d.length+1) [tree d] ∧ pack (d.length+1) (tree d) = d ∧
    Sorted (parts d).1 ∧ ∀ e ∈ (parts d).1, R5ZYFirst.Native e ∧ e < d ∧ treeHead e ≤ treeHead d := by
  have h := R5ZYFirst.native_iff.mp i
  obtain ⟨a,b,_⟩ := tree_data h
  obtain ⟨s,k⟩ := children h
  exact ⟨a,b,s,fun e m => ⟨R5ZYFirst.native_iff.mpr (k e m).1,(k e m).2,
    mono_head (k e m).1 h (k e m).2.le⟩⟩
end R5ZTreeY
