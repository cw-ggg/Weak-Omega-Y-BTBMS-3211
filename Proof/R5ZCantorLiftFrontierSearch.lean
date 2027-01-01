import R5ZCantorLiftFrontierGrid
import R5WCodeBase
import R5LowUnpack
/-! Enumerate budgets and raw heads by a single natural number. The checked
input need not be standard. Returning a hit needs no descent hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine)
open R5ZHeadWF (yFace bFace)
open Weak (Word)
open BTBMS (Forest)

structure Query where
  fuel : ℕ
  left : Word
  right : Forest

def Query.number (q : Query) : ℕ :=
  Nat.pair q.fuel (Nat.pair (Encodable.encode q.left) (R5WCode.ec (R4Validity.enc q.right)))

def ask (k : ℕ) : Query :=
  let t := Nat.unpair k
  let p := Nat.unpair t.2
  ⟨t.1,(Encodable.decode p.1 : Option Word).getD [],R5Low.unpack (R5WCode.unpack p.2).1⟩

theorem Query.read (q : Query) : ask q.number = q := by
  simp only [ask,number,Nat.unpair_pair,Encodable.encodek,Option.getD_some,R5WCode.unpack_ec,R5Low.recover]

variable (f : Recognizer yFace) (g : Recognizer bFace)
  (L : Machine Word Forest) (M : Machine Forest Word)

def examine (q : Query) : Bool := alarm f g L M q.fuel q.left q.right

def search (k : ℕ) : Option Query :=
  ((List.range k).find? (fun i => examine f g L M (ask i))).map ask

theorem found {k : ℕ} {q : Query} (e : search f g L M k = some q) :
    (∃ i < k, ask i = q) ∧ examine f g L M q = true ∧ ¬ Tests L M := by
  obtain ⟨i,t,rfl⟩ := Option.map_eq_some_iff.mp e
  have h := List.find?_some t
  exact ⟨⟨i,List.mem_range.mp (List.mem_of_find?_eq_some t),rfl⟩,h,refuted f g L M _ h⟩

theorem missed (k : ℕ) : search f g L M k = none ↔
    ∀ i < k, examine f g L M (ask i) = false := by
  simp [search,List.find?_eq_none]

theorem exhaustive (t : Reached L M) : ¬ Tests L M ↔
    ∃ k, ∀ m ≥ k, ∃ q, search f g L M m = some q := by
  constructor
  · intro bad
    obtain ⟨n,x,y,a⟩ := (detected f g L M t).mp bad
    let q : Query := ⟨n,x,y⟩
    refine ⟨q.number+1,fun m h => ?_⟩
    cases e : search f g L M m with
    | none =>
      have j := (missed f g L M m).mp e q.number h
      rw [q.read] at j
      have v : true = false := a.symm.trans j
      contradiction
    | some b => exact ⟨b,rfl⟩
  rintro ⟨k,h⟩
  obtain ⟨q,e⟩ := h k le_rfl
  exact (found f g L M e).2.2

end R5Z.Cantor.Queries.LiftRun.Frontier
