import R5ZFrontWeakOrderRead
import R5ZFrontBook

/-! 全 1 普通尾的原号支撑为空，偶孩子的低区也为空。 -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5ZFrontWeakOrder
open R5Z.Cantor R5ZFrontBook R5ZStableScanY R5ZStableLineY
open R5ZTipOrder (All)
open R5ZTipStruct (Tip Packet Tree collect)
open Weak (Word)
open R5ZTipDepth (Port)
open R5ZCheck.Outer (chunks split_cons)

theorem pieces (n : ℕ) : chunks 1 (List.replicate n 1) = List.replicate n [1] := by
  have h : R5ZCheck.Outer.split 1 (List.replicate n 1) = ([],List.replicate n []) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,split_cons,if_pos rfl,ih,List.replicate_succ]
  rw [chunks,h,List.map_replicate]

theorem no_names (n : ℕ) : leaves (Codec.words.read (List.replicate n 1)).term = [] := by
  change leaves (Weak.cnf R5Z.CrownThin.primitive _).term = []
  rw [Weak.cnf,pieces,List.map_replicate]
  change leaves (Sized.collect ((List.replicate n (Sized.nil : Weak.Pack)).foldl (push Ylt) []).reverse).term = []
  rw [Sized.form]
  have h (m : ℕ) (ys : List Weak.Pack) (i : ∀ y ∈ ys, y = Sized.nil) :
      ∀ y ∈ (List.replicate m (Sized.nil : Weak.Pack)).foldl (push Ylt) ys, y = Sized.nil := by
    induction m generalizing ys with
    | zero => exact i
    | succ m ih =>
      rw [List.replicate_succ,List.foldl_cons]
      apply ih
      intro y j
      rcases List.mem_cons.mp j with e|e
      · exact e
      exact i _ ((List.dropWhile_sublist _).subset e)
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x i
  obtain ⟨_,k,z⟩ := Weak.mem_number _ |>.mp i
  obtain ⟨y,q,rfl⟩ := List.mem_map.mp k
  rw [h n [] (by simp) y (List.mem_reverse.mp q)] at z
  contradiction

theorem no_indices (p : Port Word) (n : ℕ) : (weak p).code.leaves (List.replicate n 1) = [] := by
  change R5ZTipCompress.indices Codec.words [List.replicate n 1] = []
  apply List.eq_nil_iff_forall_not_mem.mpr
  simp [R5ZTipCompress.indices,Codec.directory,Table.inside,no_names]

variable (p : Port Word)
local notation "A" => R5ZFrontBook.weak p

theorem no_support (d n i : ℕ) : (tree d n (List.replicate i evenTree)).support (weak p).code.leaves = [] := by
  have z : (weak p).code.leaves [] = [] := no_indices p 0
  have nils (n : ℕ) : (List.replicate n ([] : List ℕ)).flatten = [] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.flatten_cons,ih,List.nil_append]
  simp [tree,up,even_def,empty,Tree.support,Tip.support,Packet.support,R5ZTipStruct.chargeSupport,
    z,no_indices p,nils]

theorem node_material (E : Rule Word) (e : E two (R5ZTipCompress.YSide.encode [1,2,4]) [])
    (d n : ℕ) : ReadTree A E (node d n) := by
  have a : ReadPacket A E empty := .mk (by simp) (units_tail 0)
  have k (d n : ℕ) : ReadPacket A E (up (d,n)) := by
    refine .mk ?_ (units_tail n)
    intro u i
    obtain rfl := (List.mem_replicate.mp i).2
    exact .mk .dual a
  cases d with
  | zero =>
    refine .mk (.odd (List.forall_mem_singleton.mpr (k 0 0)) ?_) a
    intro t i
    obtain rfl := (List.mem_replicate.mp i).2
    exact .mk (.even e (by simp [collect])) a
  | succ d => exact .mk (.odd (List.forall_mem_singleton.mpr (k d (n+1))) (by simp)) a

theorem material {ts : List YTree} (f : Fits ts) (x : Word) :
    Reads A x ts ∧ All (ReadTree A (DistinctGrade Word)) ts := by
  have v := (R5ZTipExtend.weak_frames [] (by simp [All]) p.depth).valid _ small_head.1
  have h : Physical A two (R5ZTipCompress.YSide.encode [1,2,4]) [] :=
    ⟨⟨[4],v,rfl,rfl⟩,by simp [All],by simp,by simp⟩
  have k : DistinctGrade Word two (R5ZTipCompress.YSide.encode [1,2,4]) [] := fun _ i => nomatch i
  induction f with
  | nil => exact ⟨⟨by simp [All],List.nil_subset _⟩,by simp [All]⟩
  | @cons ts d n _ _ ih =>
    refine ⟨⟨List.forall_mem_cons.mpr ⟨node_material p _ h d n,ih.1.1⟩,?_⟩,
      List.forall_mem_cons.mpr ⟨node_material p _ k d n,ih.2⟩⟩
    have z : (node d n).support (weak p).code.leaves = [] := by
      cases d with
      | zero => exact no_support p 0 0 n
      | succ d => exact no_support p d (n+1) 0
    rw [List.flatMap_cons,z,List.nil_append]
    exact ih.1.2
end R5ZFrontWeakOrder
