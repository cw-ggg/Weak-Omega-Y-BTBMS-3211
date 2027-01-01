import R5ZCantorLayers
/-! Joint collection of high heads and of the actual CNF leaves in ordinary tails.
    The two lists are kept separate through the last indexing operation. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Cantor
open Codec (Native)
open R5Z.ChargeLabel (Layer Valid budget oldLeaves)
open R5Z.Cantor.Small (Label score)
variable {H α : Type}

/-- A named forest ending in an ordinary value. The children of a node end in its exponent. -/
inductive Named (H α : Type) where
  | tail (value : α)
  | node (head : H) (kids rest : Named H α)

namespace Named
variable {t : Named H α} {ts : List (Named H α)} {n : ℕ}

noncomputable def heads : Named H α → List H :=
  Named.rec (motive := fun _ => List H) (fun _ => []) (fun h _ _ u v => h :: (u ++ v))

noncomputable def values : Named H α → List α :=
  Named.rec (motive := fun _ => List α) (fun x => [x]) (fun _ _ _ u v => u ++ v)

noncomputable def height : Named H α → ℕ :=
  Named.rec (motive := fun _ => ℕ) (fun _ => 1) (fun _ _ _ u v => max u v + 1)

def scanStep (prev : Named H α → List H × List α) : Named H α → List H × List α
  | .tail x => ([],[x])
  | .node h u v =>
    let l := prev u
    let r := prev v
    (h :: (l.1 ++ r.1),l.2 ++ r.2)

def scanAt : ℕ → Named H α → List H × List α :=
  Nat.rec (motive := fun _ => Named H α → List H × List α) (fun _ => ([],[]))
    (fun _ => scanStep)

theorem scan (b : height t ≤ n) : scanAt n t = (heads t,values t) := by
  induction t generalizing n with
  | tail x =>
    change 1 ≤ n at b
    cases n with
    | zero => omega
    | succ => rfl
  | node h u v hu hv =>
    change max (height u) (height v) + 1 ≤ n at b
    cases n with
    | zero => omega
    | succ i =>
      change scanStep (scanAt i) (.node h u v) = _
      rw [scanStep,hu (n:=i) (by omega),hv (n:=i) (by omega)]
      rfl

def large (n : ℕ) (ts : List (Named H α)) := ts.flatMap fun t => (scanAt n t).1
def small (n : ℕ) (ts : List (Named H α)) := ts.flatMap fun t => (scanAt n t).2

theorem flat_same {β γ : Type} {l : List β} {f g : β → List γ}
    (e : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,e _ List.mem_cons_self,
      ih (fun _ m => e _ (List.mem_cons_of_mem _ m))]

theorem high_eq (b : ∀ t ∈ ts, height t ≤ n) : large n ts = ts.flatMap heads := by
  unfold large
  exact flat_same (fun t m => congrArg Prod.fst (scan (b t m)))

theorem low_eq (b : ∀ t ∈ ts, height t ≤ n) : small n ts = ts.flatMap values := by
  unfold small
  exact flat_same (fun t m => congrArg Prod.snd (scan (b t m)))

structure Books (H α : Type) where
  high : List H
  old : List α

variable [LinearOrder H] [LinearOrder α] {C : Codec α} {N : Names α}

def books (C : Codec α) (n : ℕ) (ts : List (Named H α)) : Books H α :=
  ⟨((large n ts).insertionSort (· ≤ ·)).dedup,C.directory (small n ts)⟩

structure Input (N : Names α) (n : ℕ) (ts : List (Named H α)) : Prop where
  depth : ∀ t ∈ ts, height t ≤ n
  native : Native N (ts.flatMap values)

structure Covers (N : Names α) (C : Codec α) (ts : List (Named H α)) (w : Books H α) : Prop where
  high_order : w.high.Pairwise (· < ·)
  high : ∀ h, h ∈ w.high ↔ h ∈ ts.flatMap heads
  old : w.old = C.directory (ts.flatMap values)
  valid : Table.Valid N.score w.old

theorem covers (p : C.Ready N) (b : Input N n ts) : Covers N C ts (books C n ts) := by
  have r : (books C n ts).old = C.directory (ts.flatMap values) := by
    change C.directory (small n ts) = _
    rw [low_eq b.depth]
  refine ⟨?_,?_,r,by rw [r];exact p.valid b.native⟩
  · let l := (large n ts).insertionSort (· ≤ ·)
    have a : l.dedup.Pairwise (· ≤ ·) :=
      (List.pairwise_insertionSort _ _).sublist (List.dedup_sublist l)
    exact List.Pairwise.imp₂ (fun _ _ k q => lt_of_le_of_ne k q) a (List.nodup_dedup l)
  intro h
  simp only [books,List.mem_dedup,List.mem_insertionSort,high_eq b.depth]

end Named
end R5Z.Cantor
