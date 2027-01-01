import R5ZFrontGateStep
import R5ZLiftJointYTree
import R5ZTipDescentOrder

/-! Restore just the initial root of the compact word, as in projection. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace R5ZFrontGate
open R5Z R5Z.Cantor R5ZZoneYRun R5ZTreeY R5ZRaisedY R5ZRaiseJointY
open R5Z.Cantor.Codec (words words_ok)
open R5Z.Letter (Word Blocks)
open R5ZHeadWF (yFace wellY)
open R5Z.Cantor.Queries
open R5Z.Cantor.Queries.LiftRun (yRun)
variable {n : ℕ} {f d v : Word} {bs ds : Blocks}

theorem rename_first {k : Word → Option Word} (a : R5ZYFirst.Native d)
    (p : Queries.On Y Y k (supportLeaves d)) (e : rename k d = some v) :
    rename k (treeHead d) = some (treeHead v) := by
  obtain ⟨_,r,h,j⟩ := R5ZLiftJointY.native_on a p
  obtain rfl := Option.some.inj (r.symm.trans e)
  rw [R5ZTreeSY.single_node a,R5ZTreeSY.single_node h] at j
  change Named.mapStep (rename k) (words.rename k) (Named.mapAt (rename k) (words.rename k) d.length) (.node _ _ _) = _ at j
  simp only [Named.mapStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Named.node.injEq] at j
  obtain ⟨_,u,_,_,_,_,rfl,_⟩ := j
  exact u

theorem restore_first (r : Raised (table n f) f (v::bs))
    (p : promote f = some (book f,d::ds))
    (e : rename (relabel (book f) (table n f)) d = some v) :
    rename (relabel (book f) (table n f)) (treeHead d) = some (treeHead v) ∧
      treeHead d ≤ treeHead v ∧ yFace.Fin (treeHead d) ∧
      On Y Y (relabel (book f) (table n f)) (supportLeaves (treeHead d)) := by
  have c := (R5ZCoverY.of_raise r.head p).1
  have t : ∀ z ∈ supportLeaves d, ∃ i < (book f).old.length + (book f).high.length,
      z = words.tag i := fun z j => (c.full z).mp (List.mem_flatMap.mpr ⟨_,List.mem_cons_self,j⟩)
  have b := r.ext
  have a := c.supply _ List.mem_cons_self
  have u := R5ZLiftAcrossOrder.reprice_on Heads.weak_model b.src.old.order b.src.high
    b.dst.old.order b.dst.high b.old b.high t
  have q := rename_first a u e
  have m : treeHead d ∈ Named.heads (tree d) := by rw [R5ZTreeSY.single_node a];exact .head _
  have sub := R5ZTreeSY.head_subset a m
  refine ⟨q,?_,⟨R5ZTreeSY.heads a _ m,?_⟩,u.sub sub⟩
  case refine_2 =>
    intro z j
    obtain ⟨i,_,g⟩ := t z (sub j)
    exact ⟨i,g⟩
  apply R5ZTipDescent.stretch Heads.weak_model wellY (k:=reindex (book f) (table n f))
    (n:=(book f).old.length + (book f).high.length) (fun _ => b.total) _ _
    (R5ZTreeSY.heads a _ m) (fun _ j => t _ (R5ZTreeSY.head_subset a m j)) q
  · intro i j x y l g h
    exact R5ZLiftAcrossOrder.slot_lt b.src.old.order b.src.high b.dst.old.order b.dst.high l g h
  intro i _
  change relabel _ _ (words.tag i) = _
  rw [relabel,words_ok.index,Option.bind_some];rfl

/-- Outer failure is distinct from an empty word. -/
def read (n : ℕ) (f : Word) : Option (Option Word) := do
  let (b,ds) ← promote f
  match first ds with
  | none => return none
  | some x => return some (← rename (relabel b (table n f)) x)

theorem read_eq (r : Raised (table n f) f bs) : read n f = some (first bs) := by
  obtain ⟨ds,p,_⟩ := R5ZCoverY.real r.head
  change promote f = _ at p
  have l := Table.map_iff.mp (r.map p)
  cases l with
  | nil => rw [read,p];rfl
  | cons e _ =>
    have a := (restore_first r p e).1
    simp only [read,p,Option.bind_eq_bind,Option.bind_some,first,List.head?_cons,Option.map_some,a]
    rfl

/-- The first step cannot yield bottom at or above a provisional head. -/
theorem read_ge {H : Word} (a : RealHead f) (p : supportLeaves f ⊆ old n)
    (l : R5ZStableY.stable f = false) (s : Shape H) (u : supportLeaves H ⊆ old n) (h : H ≤ f) :
    ∃ x, read n f = some (some x) ∧ H ≤ x ∧ RealHead x ∧
      R5ZStableY.rank x < R5ZStableY.rank f ∧ supportLeaves x ⊆ old (n+(book f).high.length) := by
  obtain ⟨bs,r⟩ := mount_more a (padded a p)
  have k := mt (first_iff r s u).mpr h.not_gt
  rw [read_eq r]
  cases e : first bs with
  | none => simp [e] at k
  | some x =>
    refine ⟨_,rfl,le_of_not_gt (fun m => k ?_),first_info r l e⟩
    simpa [e] using m
end R5ZFrontGate
