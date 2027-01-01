import R5ZTreeSYNames
import R5ZCantorCalls
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5ZTreeSY
open R5Z.Letter hiding Stop
open R5Z.Cantor R5ZZoneYRun R5ZTreeY
open R5Z.Cantor.Queries (Fixed)
variable {x d h v : Word} {ds es : Blocks} {s t : Tree} {n : ℕ}

def packetNames (ds : Blocks) (v : Word) :=
  ds.flatMap names ++ if v = [] then [] else [v]

theorem directory_append : x ∈ Codec.words.directory (ds ++ es) ↔
    x ∈ Codec.words.directory ds ∨ x ∈ Codec.words.directory es := by
  simp only [member_directory,List.mem_append,or_and_right,exists_or]

theorem graph_support (g : Graph ds v t) (a : LettersOK ds) :
    x ∈ Codec.words.directory (packetNames ds v) ↔
      x ∈ Codec.words.directory (Named.values t) ∨ ∃ h ∈ Named.heads t, x ∈ supportLeaves h := by
  induction g with
  | @tail v _ =>
    change x ∈ Codec.words.directory (packetNames [] v) ↔
      x ∈ Codec.words.directory [v] ∨ ∃ h ∈ ([] : Blocks), x ∈ supportLeaves h
    by_cases e : v = []
    · have y : leaves (Codec.words.read []).term = [] := rfl
      simp [packetNames,e,member_directory,y]
    simp [packetNames,e]
  | @node h es u s ds v t hh g _ left right =>
    obtain ⟨i,j⟩ := List.forall_mem_cons.mp a
    have m := children i
    rw [(joined hh.2 g.data.1 g.data.2.1).2.2] at m
    have b : LettersOK es := fun _ k => (m.2 _ k).1
    have eq : packetNames ((h ++ raw es u) :: ds) v =
        names h ++ (packetNames es u ++ packetNames ds v) := by
      simp only [packetNames,List.flatMap_cons,names_join hh b g.data.2.1,List.append_assoc]
    change _ ↔ x ∈ Codec.words.directory (Named.values s ++ Named.values t) ∨
        ∃ k ∈ h :: (Named.heads s ++ Named.heads t), x ∈ supportLeaves k
    rw [eq,directory_append,directory_append,left b,right j,directory_append]
    simp only [List.mem_cons,List.mem_append,or_and_right,exists_or,exists_eq_left,supportLeaves,
      or_assoc,or_left_comm]

/-- 单块的全部普通支撑恰来自树值和每一枚实头的普通支撑。 -/
theorem support_iff (a : R5ZYFirst.Native d) :
    x ∈ supportLeaves d ↔ x ∈ Codec.words.directory (Named.values (tree d)) ∨
      ∃ h ∈ Named.heads (tree d), x ∈ supportLeaves h := by
  have i := R5ZYFirst.native_iff.mp a
  have eq : packetNames [d] [] = names d := by simp [packetNames]
  rw [supportLeaves,←eq]
  exact graph_support (single i) (List.forall_mem_singleton.mpr i)

theorem heads (a : R5ZYFirst.Native d) : ∀ h ∈ Named.heads (tree d), RealHead h :=
  (single (R5ZYFirst.native_iff.mp a)).data.2.2.2.1

theorem fixed (a : R5ZYFirst.Native d) : ∀ x ∈ supportLeaves d, Fixed Y x :=
  (Codec.word_ready.valid (native_names (R5ZYFirst.native_iff.mp a))).fixed

theorem values_subset (a : R5ZYFirst.Native d) :
    Codec.words.directory (Named.values (tree d)) ⊆ supportLeaves d :=
  fun _ m => (support_iff a).mpr (.inl m)

theorem head_subset (a : R5ZYFirst.Native d) (m : h ∈ Named.heads (tree d)) :
    supportLeaves h ⊆ supportLeaves d := fun _ k => (support_iff a).mpr (.inr ⟨_,m,k⟩)

theorem fixed_values (a : R5ZYFirst.Native d) :
    ∀ x ∈ Codec.words.directory (Named.values (tree d)), Fixed Y x :=
  fun x m => fixed a x (values_subset a m)

theorem fixed_heads (a : R5ZYFirst.Native d) :
    ∀ h ∈ Named.heads (tree d), ∀ x ∈ supportLeaves h, Fixed Y x :=
  fun _ m x k => fixed a x (head_subset a m k)

theorem height (a : R5ZYFirst.Native d) : Named.height (tree d) ≤ d.length + 1 :=
  (native_tree a).1.depth _ List.mem_cons_self

theorem single_node (a : R5ZYFirst.Native d) :
    tree d = .node (treeHead d) (forest (parts d).1 (parts d).2) (.tail []) :=
  tree_eq (R5ZYFirst.native_iff.mp a)

theorem recover (a : R5ZYFirst.Native d) (b : Named.height (tree d) ≤ n) :
    writeAt n (tree d) = ([d],[]) ∧ R5ZTreeY.pack n (tree d) = d := by
  have q := (single (R5ZYFirst.native_iff.mp a)).write b
  exact ⟨q,by rw [R5ZTreeY.pack,q];rfl⟩

/-- 也适用于由另一侧传回的树，输入须逐头、逐值、顺序、单节点及高度合格。 -/
theorem recover_iff (r : ∀ h ∈ Named.heads t, RealHead h) (v : Codec.Native Y (Named.values t))
    (o : Named.Ordered t) (z : ∃ h s, t = .node h s (.tail [])) (b : Named.height t ≤ n) :
    R5ZTreeY.pack n t = d ↔ R5ZYFirst.Native d ∧ tree d = t := by
  obtain ⟨h,s,rfl⟩ := z
  exact single_inverse (h:=h) (s:=s) ⟨r,v⟩ o b

theorem recovered_support (r : ∀ h ∈ Named.heads t, RealHead h) (v : Codec.Native Y (Named.values t))
    (o : Named.Ordered t) (z : ∃ h s, t = .node h s (.tail [])) (b : Named.height t ≤ n) :
    x ∈ supportLeaves (R5ZTreeY.pack n t) ↔ x ∈ Codec.words.directory (Named.values t) ∨
      ∃ h ∈ Named.heads t, x ∈ supportLeaves h := by
  obtain ⟨a,e⟩ := (recover_iff r v o z b).mp rfl
  rw [support_iff a,e]
end R5ZTreeSY
