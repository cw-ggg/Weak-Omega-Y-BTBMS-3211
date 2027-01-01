import R5ZTreeYBuild
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZTreeY
open R5Z.Letter hiding Stop
open R5Z R5Z.Cantor R5ZZoneYRun R5ZYZone
variable {d e h k u v w x y : Word} {ds es : Blocks} {s t : Tree} {n : ℕ}

theorem Graph.heads (a : Graph ds u s) (m : d ∈ ds) : treeHead d ∈ Named.heads s := by
  induction a with
  | tail => contradiction
  | node h y _ _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · rw [(joined h.2 y.data.1 y.data.2.1).2.1];exact List.mem_cons_self
    exact .tail _ (List.mem_append_right _ (ih m))

theorem Graph.sorted_next (a : Graph ds u s) (b : Graph es v t) (g : RealHead h)
    (r : Named.Next h s t) (k : Sorted es) : Sorted ((h ++ raw ds u) :: es) := by
  cases b with
  | tail => exact List.pairwise_singleton _ _
  | @node j ys z p _ _ _ m y _ =>
    have l : j ++ raw ys z ≤ h ++ raw ds u := by
      rcases r with r|⟨rfl,r⟩
      · exact (head_lt m.2 g.2 (raw_ok y.data.1 y.data.2.1).2.1 r).le
      rcases r with rfl|r
      · obtain ⟨rfl,rfl⟩ := a.unique y;exact le_rfl
      exact ((R5Z.Thin.lex_left _ _ _).mpr (y.strict a r)).le
    refine List.pairwise_cons.mpr ⟨?_,k⟩
    intro i n
    rcases List.mem_cons.mp n with rfl|n
    · exact l.not_gt
    exact (le_trans (le_of_not_gt ((List.pairwise_cons.mp k).1 _ n)) l).not_gt

theorem Graph.ordered_iff (g : Graph ds v t) : Named.Ordered t ↔ LettersOK ds ∧ Sorted ds := by
  refine ⟨?_,fun k => (g.ordered k.1 k.2).1⟩
  intro b
  induction g with
  | tail => exact ⟨by simp [LettersOK],.nil⟩
  | node h y z l r =>
    cases b with
    | node a b k j =>
      obtain ⟨p,s⟩ := l a
      obtain ⟨q,f⟩ := r b
      have i := put h p s (fun _ m => k _ (y.heads m)) y.data.2.1
      exact ⟨List.forall_mem_cons.mpr ⟨i,q⟩,y.sorted_next z h j f⟩

def Form (t : Tree) := (∀ h ∈ Named.heads t, RealHead h) ∧ Codec.Native Y (Named.values t)

theorem form_iff : Form t ↔ ∃ ds v, Graph ds v t := by
  refine ⟨?_,by rintro ⟨_,_,a⟩;exact ⟨a.data.2.2.2.1,a.data.2.2.1⟩⟩
  intro h
  induction t with
  | tail x => exact ⟨_,_,.tail (h.2 _ (List.mem_singleton_self _))⟩
  | node k s t l r =>
    obtain ⟨m,y⟩ := List.forall_mem_cons.mp h.1
    obtain ⟨a,b⟩ := List.forall_mem_append.mp y
    obtain ⟨i,j⟩ := List.forall_mem_append.mp h.2
    obtain ⟨_,_,u⟩ := l ⟨a,i⟩
    obtain ⟨_,_,v⟩ := r ⟨b,j⟩
    exact ⟨_,_,.node m u v⟩

theorem inverse (f : Form t) (o : Named.Ordered t) (b : Named.height t ≤ n) :
    writeAt n t = (ds,v) ↔ LettersOK ds ∧ Sorted ds ∧ Point v ∧ forest ds v = t := by
  obtain ⟨_,_,g⟩ := form_iff.mp f
  rw [g.both b]
  exact ⟨fun a => ⟨(a.ordered_iff.mp o).1,(a.ordered_iff.mp o).2,a.data.2.1,a.exec⟩,
    fun a => (forest_iff a.1 a.2.2.1).mp a.2.2.2⟩

def singleNode (h : Word) (s : Tree) : Tree := .node h s (.tail [])

theorem single_inverse (f : Form (singleNode h s)) (o : Named.Ordered (singleNode h s))
    (b : Named.height (singleNode h s) ≤ n) :
    pack n (singleNode h s) = d ↔ R5ZYFirst.Native d ∧ tree d = singleNode h s := by
  obtain ⟨_,_,g⟩ := form_iff.mp f
  unfold singleNode at *
  cases g with
  | node a y z =>
    cases z with
    | tail v =>
      have k := Graph.node a y (.tail v)
      have p := (k.ordered_iff.mp o).1 _ List.mem_cons_self
      rw [pack,k.write b]
      constructor
      · intro t;cases t;exact ⟨R5ZYFirst.native_iff.mpr p,k.exec⟩
      rintro ⟨i,t⟩
      have e := (tree_iff (R5ZYFirst.native_iff.mp i)).mp t
      exact (List.cons.inj (k.unique e).1).1

theorem image : (∃ d, R5ZYFirst.Native d ∧ tree d = t) ↔
    Form t ∧ Named.Ordered t ∧ ∃ h s, t = singleNode h s := by
  constructor
  · rintro ⟨d,i,rfl⟩
    have k := R5ZYFirst.native_iff.mp i
    exact ⟨form_iff.mpr ⟨_,_,single k⟩,(tree_data k).1.ordered _ List.mem_cons_self,_,_,tree_eq k⟩
  rintro ⟨f,o,h,s,rfl⟩;exact ⟨_,(single_inverse f o le_rfl).mp rfl⟩
end R5ZTreeY
