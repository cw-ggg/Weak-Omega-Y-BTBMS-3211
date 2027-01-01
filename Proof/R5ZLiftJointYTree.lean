import R5ZCantorLiftJoint
import R5ZRaiseSelfY

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZLiftJointY
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun R5ZHeadWF
open R5ZTreeY R5ZZoneYRun R5ZRaisedY
open R5Z.Letter (Word Blocks)
open R5Z.Cantor.Codec (words words_ok)
open R5ZRenameY (Walk)
variable {v x : Word} {ds xs : Blocks} {s : Tree} {k : Word → Option Word} {n : ℕ}

/-- 逐值换名，包括空尾。保留整个输入目录作为跨片共用的关系。 -/
theorem tail_on (a : Point v) (p : On Y Y k xs) (sub : leaves (words.read v).term ⊆ xs) :
    ∃ u, words.rename k v = some u ∧ Point u ∧
      Across (R5ZRenameY.Graph xs k) (words.read v).term (words.read u).term := by
  obtain ⟨t,e⟩ := (accepts (s:=words.read v) (f:=k)).mpr (by
    intro z m;obtain ⟨_,h,_⟩ := (p.values z (sub m)).2;exact ⟨_,h⟩)
  have r : Across (R5ZRenameY.Graph xs k) (words.read v).term t.term :=
    (Across.change e).refineGraph (fun _ m _ h => ⟨sub m,h⟩)
  have b := r.lawful (R5ZReletterY.increasing p) (R5ZRenameY.normal a)
  obtain ⟨z,h,_⟩ := words_ok.write t b
  exact ⟨_,Option.map_eq_some_iff.mpr ⟨_,e,rfl⟩,⟨z,h.symm⟩,by rw [words_ok.fixed_write b];exact r⟩

/-- 在原树高度预算内直接构造目标片。头、孩子、兄弟和末值共享同一保序关系。 -/
theorem graph_on (g : Graph ds v s) (p : On Y Y k xs)
    (heads : ∀ h ∈ Named.heads s, supportLeaves h ⊆ xs)
    (tails : ∀ u ∈ Named.values s, leaves (words.read u).term ⊆ xs) (b : Named.height s ≤ n) :
    ∃ es u t, Named.mapAt (rename k) (words.rename k) n s = some t ∧ Graph es u t ∧
      List.Forall₂ (Walk (R5ZRenameY.Graph xs k) [1,2]) ds es ∧
      Across (R5ZRenameY.Graph xs k) (words.read v).term (words.read u).term := by
  induction g generalizing n with
  | tail a =>
    change 1 ≤ n at b
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨u,e,h,l⟩ := tail_on a p (tails _ List.mem_cons_self)
    exact ⟨[],u,.tail u,Option.map_eq_some_iff.mpr ⟨_,e,rfl⟩,.tail h,.nil,l⟩
  | @node h es u s ds v t a l _ ih jh =>
    change max (Named.height s) (Named.height t) + 1 ≤ n at b
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have sub := heads h List.mem_cons_self
    obtain ⟨z,e,r,_⟩ := R5ZReletterY.law.run h a k (p.sub sub)
    have w := R5ZRenameY.walk a.1 (R5ZReletterY.increasing p) (f:=k)
      (fun _ _ m => ⟨sub m.1,m.2⟩) e
    obtain ⟨cs,y,s',i,g',c,d⟩ := ih (fun _ m => heads _ (.tail _ (List.mem_append_left _ m)))
      (fun _ m => tails _ (List.mem_append_left _ m)) (n:=n) (by omega)
    obtain ⟨fs,x,t',j,f',f,q⟩ := jh (fun _ m => heads _ (.tail _ (List.mem_append_right _ m)))
      (fun _ m => tails _ (List.mem_append_right _ m)) (n:=n) (by omega)
    refine ⟨_,_,.node z s' t',?_,.node r g' f',.cons (R5ZRaiseSelfY.node_walk a r w c
      l.data.1 g'.data.1 l.data.2.1 g'.data.2.1 d) f,q⟩
    change Named.mapStep (rename k) (words.rename k) (Named.mapAt (rename k) (words.rename k) n)
      (.node h s t) = _
    rw [Named.mapStep,e,i,j];rfl

/-- 从普通支撑上的 On 同时得到字母换名和实际树的逐节点执行。 -/
theorem native_on (a : R5ZYFirst.Native x) (p : On Y Y k (supportLeaves x)) :
    ∃ y, rename k x = some y ∧ R5ZYFirst.Native y ∧
      Named.mapAt (rename k) (words.rename k) (x.length+1) (tree x) = some (tree y) := by
  have i := R5ZYFirst.native_iff.mp a
  obtain ⟨y,e⟩ := (rename_defined (w:=x) (f:=k)).mpr (by
    intro z m;obtain ⟨_,h,_⟩ := (p.values z m).2;exact ⟨_,h⟩)
  have inc := R5ZReletterY.increasing p
  have w := R5ZRenameY.walk i inc (fun _ _ => id) e
  refine ⟨_,e,R5ZYFirst.native_iff.mpr (R5ZRenameYFull.internal i inc e),?_⟩
  obtain ⟨es,u,t,m,g,l,r⟩ := graph_on (single i) p (fun _ h => R5ZTreeSY.head_subset a h)
    (fun _ h _ q => R5ZTreeSY.values_subset a (member_directory.mpr ⟨_,h,q⟩)) (R5ZTreeSY.height a)
  have emp : u = [] := (empty_term g.data.2.1).mp (zero_of_across r.reverse rfl)
  subst u
  cases l with
  | cons h rest =>
    cases rest
    obtain rfl := R5ZRaiseJointY.unique inc h w
    rw [←g.exec] at m
    exact m

end R5ZLiftJointY
