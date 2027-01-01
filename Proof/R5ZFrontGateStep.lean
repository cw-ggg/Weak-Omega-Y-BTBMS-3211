import R5ZFrontGateLocal

/-! One step of the provisional comparison, before any return test on H. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZFrontGate
open R5Z R5Z.Cantor R5ZZoneYRun R5ZTreeY R5ZRaisedY R5ZRaiseJointY
open R5Z.Cantor.Codec (words)
open R5Z.Letter (Word Blocks)
open R5Z.Outer.Y (initial)
open R5Z.Cantor.Queries.LiftRun (yRun)
open R5ZHeadWF (yFace)
variable {H f d : Word} {n : ℕ} {bs : Blocks}

theorem literal {u : Word} (p : u ≠ []) (a : High initial u) (b : bit (4 :: u) = false) :
    Frame u u [] [] ∧ topped u [] = [4 :: u] := by
  have e : cap u = 4 :: u := congrArg (List.cons 4) ((changed_star a).1.mpr b)
  have cut := cut_add a.1 (w:=[]) (xs:=[]) rfl
  rw [List.append_nil] at cut
  exact ⟨⟨cut,a,by simp [Sevens],by simp,.nil,trivial⟩,by rw [topped,if_neg p,e];rfl⟩

theorem compare (r : Raised (table n f) f bs) (s : Shape H) (u : supportLeaves H ⊆ old n) :
    f < H ↔ bs < [H] := by
  obtain ⟨g,rfl,l,t,h,b⟩ := s
  obtain ⟨a,y⟩ := literal t h b
  obtain ⟨x,z,e,j,k⟩ := r.trace
  obtain ⟨w,_,_,p,_,c,q,_⟩ := R5ZRaiseImageY.restored r.internal r.sorted
  obtain rfl := List.append_cancel_left (as:=anchor) (j.symm.trans p)
  rw [←q,←y,c.order a,base,base,Thin.lex_left,e]
  simp only [List.cons_lt_cons_iff,lt_self_iff_false,false_or,true_and]
  exact k.order r.ext.dst (local_trace l h u)

theorem strip (a : R5ZYZone.Internal d) (h : HeadShape H) :
    d < H ↔ treeHead d < H := by
  obtain ⟨k,p,v,e⟩ := R5ZTreeY.decompose a
  have l : treeHead d ≤ d := by
    conv => rhs; rw [e]
    exact le_of_not_gt (List.prefix_append _ _).le
  refine ⟨fun j => l.trans_lt j,fun j => ?_⟩
  have t := R5ZTreeY.head_lt (v:=[]) k.2 h (raw_ok p v).2.1 j
  rwa [List.append_nil,←e] at t

def first (bs : Blocks) := bs.head?.map treeHead

theorem first_iff (r : Raised (table n f) f bs) (s : Shape H) (u : supportLeaves H ⊆ old n) :
    f < H ↔ ∀ x ∈ first bs, x < H := by
  rw [compare r s u]
  cases bs with
  | nil => exact iff_of_true List.Lex.nil (by simp [first])
  | cons d ds =>
    obtain ⟨_,e,_,_,h,_⟩ := s
    have k : HeadShape H := ⟨_,e,fun _ j => (by decide : 6 < 7).trans (h.1 _ j)⟩
    simp [first,List.cons_lt_cons_iff,strip (r.internal d List.mem_cons_self) k]

theorem first_info {x : Word} (r : Raised (table n f) f bs) (a : R5ZStableY.stable f = false)
    (m : x ∈ first bs) : RealHead x ∧ R5ZStableY.rank x < R5ZStableY.rank f ∧
      supportLeaves x ⊆ old (n+(book f).high.length) := by
  obtain ⟨d,j,rfl⟩ := Option.map_eq_some_iff.mp m
  have t := List.mem_of_mem_head? j
  have i := R5ZYFirst.native_iff.mpr (r.internal d t)
  have h : treeHead d ∈ Named.heads (tree d) := by rw [R5ZTreeSY.single_node i];exact .head _
  obtain ⟨_,p,_⟩ := R5ZCoverY.real r.head
  obtain ⟨b,z⟩ := R5ZRaiseSelfY.raised_reindex r p
  obtain ⟨v,l⟩ := R5ZStableY.reindex_drop r.head a p b z (.inr ⟨d,t,h⟩)
  refine ⟨v,l,?_⟩
  intro y w
  have e := R5ZRenameY.directory_mem.mpr ⟨d,t,R5ZTreeSY.head_subset i h w⟩
  rcases r.directory.mp e with ⟨_,k,rfl⟩ | ⟨_,k,rfl⟩
  · have q := List.idxOf_lt_length_of_mem (r.ext.old k)
    simp only [table,old,R5ZRaiseImageY.common,List.length_map,List.length_range] at q
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr (q.trans_le (Nat.le_add_right _ _)),rfl⟩
  have q := Nat.add_lt_add_left (List.idxOf_lt_length_of_mem k) n
  simp only [table,old,R5ZRaiseImageY.common,List.length_map,List.length_range]
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr q,rfl⟩
end R5ZFrontGate
