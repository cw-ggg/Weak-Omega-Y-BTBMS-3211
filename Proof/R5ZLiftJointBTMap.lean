import R5ZLiftJointBTAlign

/-! 单一目录上的各头与各普通尾独立换名，再按原树装回。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5ZLiftJointBT
open BTBMS R5ZSupportBT R5ZTreeBT R5ZRenameBT
open R5ZZoneBTRun hiding Result
open R5Z.Cantor
open R5Z.Cantor.Codec (forests forests_ok)
open R5ZBTMaterial (paintAll)
variable {S : List Forest} {g : Map} {x y : Forest} {t : T} {n : ℕ}

/-- 叶替换只用该尾的原生性和目录包含。允许空尾。 -/
theorem value_run (v : Table.Valid B.score S) (h : On S g)
    (a : Supplied x) (m : y ∈ Named.values (tree x)) (sub : supportLeaves x ⊆ S) :
    ∃ z, forests.rename g y = some z ∧ Related S g y z := by
  obtain ⟨i,rfl⟩ := native_tree a _ m
  have k (b) (e : b ∈ R5Z.Cantor.leaves (forests.read (B.raw i)).term) : b ∈ S := by
    apply sub
    exact (R5ZTreeSB.support_iff a).mpr (.inl (R5ZTreeSB.mem_directory.mpr ⟨_,m,e⟩))
  obtain ⟨t,c⟩ := (accepts (s:=forests.read (B.raw i)) (f:=g)).mpr
    fun b e => (h.defined b (k b e)).imp fun _ l => l.1
  have r : Across (Graph S g) (forests.read (B.raw i)).term t.term :=
    (Across.change c).refineGraph fun b e _ l => ⟨k b e,l⟩
  have w := r.lawful (h.increasing v) (forests_ok.read i).1
  obtain ⟨j,d,_⟩ := forests_ok.write _ w
  exact ⟨forests.write t,Option.map_eq_some_iff.mpr ⟨_,c,rfl⟩,⟨i,rfl⟩,⟨j,d.symm⟩,
    by rw [forests_ok.fixed_write w];exact r⟩

theorem head_run (v : Table.Valid B.score S) (h : On S g)
    (a : Supplied x) (m : y ∈ Named.heads (tree x)) (sub : supportLeaves x ⊆ S) :
    ∃ z, RealHead y ∧ Result S g y z ∧ RealHead z := by
  have l := all_real a y m
  obtain ⟨z,r⟩ := actual h v l.1 (by
    rw [← support_exact]
    exact fun _ e => sub ((R5ZTreeSB.support_iff a).mpr (.inr ⟨_,m,e⟩)))
  exact ⟨z,l,r,R5ZRenameBTFull.real l v h r⟩

theorem plain_run (h : On S g) (l : Base x) (e : forests.rename g x = some y)
    (r : Related S g x y) : Base y ∧ Placed S g (plain x) (plain y) := by
  rcases l with rfl|⟨cs,i⟩
  · have eq : Tree.empty = y := Option.some.inj e
    subst y
    exact ⟨.inl rfl,fun _ => .nil⟩
  have pos : Positive y := by
    obtain ⟨j,b⟩ := r.2.1
    rw [← b]
    apply native_pos j
    intro z
    have a := r.inverse (fun _ _ u => h.back u)
    have eq : y = .empty := b.symm.trans z
    rw [eq] at a
    have d : Tree.empty = x := Option.some.inj a
    rw [← d] at i;contradiction
  refine ⟨.inr pos,?_⟩
  obtain ⟨ds,j⟩ := pos
  intro s t f n w
  have b := congrArg Tree.node i
  have c := congrArg Tree.node j
  rw [R5ZPaste.node_cols] at b c
  rw [b,c] at r
  have a := Align.gap (n:=n) w.one r (cs:=[]) (ds:=[]) (f:=f) (t:=t)
    (fun _ e => by contradiction) (fun _ e => by contradiction) .nil
  rw [List.append_nil,List.append_nil,w.root] at a
  rw [plain,plain,put_nil,put_nil,i,j]
  exact a

/-- 树归纳同时给出实际映射方程、可重读形状与任意允许栈上的对齐。 -/
theorem map_layer (h : On S g) (a : Shape t)
    (r : ∀ x ∈ Named.heads t, ∃ y, RealHead x ∧ Result S g x y ∧ RealHead y)
    (k : ∀ x ∈ Named.values t, ∃ y, forests.rename g x = some y ∧ Related S g x y)
    (l : Named.height t ≤ n) :
    ∃ u, Named.mapAt (rename g) (forests.rename g) n t = some u ∧ Shape u ∧
      Placed S g (unpack t) (unpack u) := by
  induction a generalizing n with
  | @tail x p =>
    obtain ⟨y,e,d⟩ := k x (.head _)
    obtain ⟨b,j⟩ := plain_run h p e d
    change 1 ≤ n at l
    cases n with
    | zero => omega
    | succ => exact ⟨.tail y,show Option.map Named.tail (forests.rename g x) = _ by rw [e];rfl,.tail b,j⟩
  | @node x s t _ a b i j =>
    change max (Named.height s) (Named.height t)+1 ≤ n at l
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨y,c,d,e⟩ := r x (.head _)
      obtain ⟨u,m,o,p⟩ := i (fun _ w => r _ (.tail _ (List.mem_append_left _ w)))
        (fun _ w => k _ (List.mem_append_left _ w)) (n:=n) (by omega)
      obtain ⟨v,q,z,w⟩ := j (fun _ w => r _ (.tail _ (List.mem_append_right _ w)))
        (fun _ w => k _ (List.mem_append_right _ w)) (n:=n) (by omega)
      refine ⟨.node y u v,?_,.node (R5ZTreeSB.clean e) o z,?_⟩
      · change Named.mapStep (rename g) (forests.rename g) (Named.mapAt (rename g) (forests.rename g) n) (.node x s t) = _
        rw [Named.mapStep,d.run,m,q];rfl
      exact cons (join_double c.1.1 a.blocks) (join_double e.1.1 o.blocks)
        (join_tail c e d a.blocks o.blocks p) b.blocks z.blocks w
end R5ZLiftJointBT
