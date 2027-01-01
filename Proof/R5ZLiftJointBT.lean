import R5ZLiftJointBTMap
import R5ZReletterBT

/-! 逐头换名的结果就是实际新字母的树。原字母无须是实头。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5ZLiftJointBT
open BTBMS R5ZSupportBT R5ZTreeBT R5ZRenameBT
open R5ZZoneBTRun hiding Result
open R5Z.Cantor (B Named)
open R5Z.Cantor.Queries.LiftRun
open R5Z.Cantor.Codec (forests)
open R5ZBTZone (atoms)
open R5ZHeadWF (bFace)
variable {x y : Forest} {g : Map} {n : ℕ}

theorem mapped (a : Supplied x) (h : On (atoms x) g) (r : Result (atoms x) g x y)
    (l : Named.height (tree x) ≤ n) :
    Named.mapAt (rename g) (forests.rename g) n (tree x) = some (tree y) := by
  have v := R5ZBTZone.valid (R5ZBTMaterial.standard a)
  have sub : supportLeaves x ⊆ atoms x := by rw [support_exact];exact List.Subset.refl _
  have heads := fun z m => head_run v h a (y:=z) m sub
  have vals := fun z m => value_run v h a (y:=z) m sub
  rw [tree_eq a.1] at heads vals l ⊢
  change max (Named.height (packet (layer x))) 1 + 1 ≤ n at l
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨z,b,t,k⟩ := heads _ (.head _)
    obtain ⟨u,m,o,p⟩ := map_layer h (data a).shape
      (fun _ d => heads _ (.tail _ (List.mem_append_left _ d))) (fun _ d => vals _ (List.mem_append_left _ d))
      (n:=n) (by omega)
    have j := join_tail b k t (data a).shape.blocks o.blocks p
    rw [(data a).single] at j
    have cmp := compare_all (fun _ _ _ _ i q => Related.lt h v i q)
      (R5ZRaiseImageBT.tail_align a.1 r) start.link j
    have eq := Tree.node.inj ((board_cmp.mpr cmp).eq.mp rfl)
    obtain ⟨_,s⟩ := (R5ZRenameBT.shape r a.1).1.start
    obtain ⟨_,d⟩ := (join_double k.1.1 o.blocks).start
    rw [s,d,List.tail_cons,List.tail_cons] at eq
    have e : y = join z (unpack u) := by
      rw [← R5ZPaste.node_cols y,← R5ZPaste.node_cols (join z (unpack u)),s,d,eq]
    obtain ⟨f,w⟩ := split_join (R5ZTreeSB.clean k) o.blocks
    rw [e,tree_eq (join_double k.1.1 o.blocks),f,w,o.inverse]
    change Named.mapStep (rename g) (forests.rename g) (Named.mapAt (rename g) (forests.rename g) n)
      (.node (head x) (packet (layer x)) nilT) = _
    rw [Named.mapStep,t.run,m]
    cases n with
    | zero => omega
    | succ => rfl

theorem renameTree : RenameTree bRun bFace B Supplied where
  run x a g h := by
    change R5Z.Cantor.Queries.On B B g (supportLeaves x) at h
    rw [support_exact] at h
    have k := R5ZReletterBT.on_atoms h
    obtain ⟨y,r,u,_⟩ := R5ZRenameBTFull.renamed a k
    exact ⟨y,r.run,u,mapped a k r (R5ZTreeSB.height_mu a)⟩
end R5ZLiftJointBT
