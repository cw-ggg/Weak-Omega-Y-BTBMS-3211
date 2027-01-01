import R5ZFrontOrdinaryOrderPass
import R5ZFrontBook
/-! 奇头读图上的尾资格、空叶支撑与任意偶头检查。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZFrontOrdinaryOrder
open BTBMS (Forest)
open R5Z.Cantor (Y B)
open R5Z.Cantor.Codec (word_ready forest_ready words_ok words forests)
open R5ZTipTails (Tail domain change)
open R5ZTipDepth (Port)
open R5ZTipOrder (All)
open R5ZTipStruct (Tree Tip Packet chargeSupport)
open R5ZFrontBook (Rule ReadTree ReadPacket regular DistinctGrade Physical)
open R5ZStableScanY (one plain charged)
open R5ZStableInflate (BTree Charges)
open R5ZSelfPacketBT (Reads high)
open R5ZFullTowerPacket (unpack)

theorem tails : Tail B BTBMS.Tree.empty ∧ Tail B one := by
  have nil : Tail Y [] := by
    obtain ⟨u,e⟩ := R5ZTipOrder.Y.ones 0
    have k : Y.raw u = [] := e
    rw [←k];apply (domain words_ok u).mpr;rw [k];exact fun _ i => nomatch i
  have single : Tail Y [1] := by
    obtain ⟨u,e⟩ := R5ZTipOrder.Y.ones 1
    have k : Y.raw u = [1] := e
    rw [←k];apply (domain words_ok u).mpr;rw [k];exact fun _ i => nomatch i
  obtain ⟨x,h,_,a,_⟩ := change word_ready forest_ready nil
  obtain ⟨y,g,_,b,_⟩ := change word_ready forest_ready single
  rw [R5ZStableScanY.one_swap.1] at g
  have t : words.changeSmall forests [] = some BTBMS.Tree.empty := rfl
  rw [t] at h;cases h;cases g;exact ⟨a,b⟩

def Free (q : Port Forest) (E : Rule Forest) (t : BTree) :=
  ReadTree (regular q) E t ∧ t.support (regular q).code.leaves = []

variable {q : Port Forest} {E : Rule Forest} {z u : ℕ} {p : List ℕ} {c : BTBMS.Column}
  {a : Charges} {h : List BTree} {R : R5Z.PhysBT.Stack}

theorem emptyLeaves (q : Port Forest) : (regular q).code.leaves BTBMS.Tree.empty = [] ∧
    (regular q).code.leaves one = [] := ⟨rfl,rfl⟩

theorem plain_free : Free q E (plain BTBMS.Tree.empty) := by
  exact ⟨.mk .dual (.mk (by simp) tails.1),by
    simp [plain,Tree.support,Tip.support,Packet.support,(emptyLeaves q).1]⟩

theorem prices_free (q : Port Forest) (E : Rule Forest)
    (h : c.mapM (unpack z p) = some a) : ∀ b ∈ a,
      ReadPacket (regular q) E b.2 ∧ chargeSupport (regular q).code.leaves b = [] := by
  induction c generalizing a with
  | nil => cases h;simp
  | cons x c ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_,e,_,f,rfl⟩ := h
    obtain ⟨_,n,_,v,k,_,rfl⟩ := unpacked e
    intro b m
    rcases List.mem_cons.mp m with rfl|m
    · have tail : Tail B v ∧ (regular q).code.leaves v = [] := by
        rcases k with ⟨rfl,_⟩|⟨rfl,_⟩
        · exact ⟨tails.1,(emptyLeaves q).1⟩
        exact ⟨tails.2,(emptyLeaves q).2⟩
      have t : All (Free q E) (units n) := by
        intro d i;rw [(List.mem_replicate.mp i).2];exact plain_free
      refine ⟨.mk (fun d i => (t d i).1) tail.1,?_⟩
      rw [chargeSupport,Packet.support,←List.flatMap_def,tail.2,List.append_nil]
      exact List.flatMap_eq_nil_iff.mpr fun d i => (t d i).2
    exact ih f b m

theorem free (q : Port Forest) (E : Rule Forest) (r : Reads z u p R h) : All (Free q E) h := by
  induction r with
  | nil => simp [All]
  | @node z u v i p c y T A S a k l _ _ _ _ fee _ _ _ _ _ down rest =>
    have units' := prices_free q E fee
    have hi : All (Free q E) (k.takeWhile (high i)) := fun _ j => down _ ((List.takeWhile_prefix _).subset j)
    have lo : All (Free q E) (k.dropWhile (high i)) := fun _ j => down _ ((List.dropWhile_suffix _).subset j)
    rw [All,List.forall_mem_cons]
    refine ⟨⟨.mk (.odd (fun _ j => (units' _ j).1) (fun _ j => (hi _ j).1))
      (.mk (fun _ j => (lo _ j).1) tails.1),?_⟩,rest⟩
    simp only [charged,Tree.support,Tip.support,Packet.support,←List.flatMap_def,
      List.append_eq_nil_iff,List.flatMap_eq_nil_iff]
    exact ⟨⟨fun _ j => (units' _ j).2,fun _ j => (hi _ j).2⟩,
      fun _ j => (lo _ j).2,(emptyLeaves q).1⟩

theorem book {p : Plan} {y : Forest} (q : Port Forest) (r : Source p y h) :
    R5ZFrontBook.Reads (regular q) y h ∧ All (ReadTree (regular q) (DistinctGrade Forest)) h := by
  obtain ⟨_,_,_,_,_,_,g,_⟩ := r
  have a := free q (Physical (regular q)) g
  have e := free q (DistinctGrade Forest) g
  refine ⟨⟨fun _ i => (a _ i).1,?_⟩,fun _ i => (e _ i).1⟩
  rw [List.flatMap_eq_nil_iff.mpr (fun _ i => (a _ i).2)]
  exact List.nil_subset _
end R5ZFrontOrdinaryOrder
