import R5ZCantorBlockDomain
/-! A writer for one supplied letter sees only its actual list of translated support names. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Cantor.Queries
open Ordinal hiding zero
open scoped Ordinal
variable {α β : Type} {q : Queries α} {N : Names α} {x d : α} {f : α → Option β}

abbrev BlockMap (α β : Type) := α → List β → Option β

def applyBlock (q : Queries α) (g : BlockMap α β) (f : α → Option β) (d : α) :=
  ((q.support d).mapM f).bind (g d)

def prepare (q : Queries α) (g : BlockMap α β) (f : α → Option β) (x : α) :=
  (q.blocks x).mapM (q.applyBlock g f)

def writer [LinearOrder α] (q : Queries α) (g : BlockMap α β) (read : List β → β)
    (x : α) (ys : List β) := (q.prepare g (fun a => ((q.calls x).zip ys).lookup a) x).map read

def convert [LinearOrder α] (q : Queries α) (g : BlockMap α β) (read : List β → β) :=
  q.resolve (q.writer g read)

theorem apply_iff {g : BlockMap α β} {b : β} : q.applyBlock g f d = some b ↔
    ∃ ys, (q.support d).mapM f = some ys ∧ g d ys = some b := Option.bind_eq_some_iff

theorem prepared {g : BlockMap α β} {bs : List β} (e : q.prepare g f x = some bs) :
    ∃ ys, (q.calls x).mapM f = some ys := by
  apply Table.map_all.mpr
  intro a h
  obtain ⟨d,i,b⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,u⟩ := Table.memberLeft (Table.map_iff.mp e) i
  obtain ⟨_,l,_⟩ := apply_iff.mp u
  exact Table.map_all.mp ⟨_,l⟩ _ b

variable [LinearOrder α]
theorem lookup_map {xs : List α} {ys : List β} (e : xs.mapM f = some ys) (h : x ∈ xs) :
    (xs.zip ys).lookup x = f x := by
  have u := Table.map_iff.mp e
  clear e
  unfold Table.Parallel at u
  induction u with
  | nil => contradiction
  | @cons a b l r v _ ih =>
    rcases eq_or_ne x a with rfl|k
    · simp [v]
    have g := ih ((List.mem_cons.mp h).resolve_left k)
    simp [List.lookup,show (x == a) = false from beq_eq_false_iff_ne.mpr k,g]

theorem Step.equation (a : q.Step N) (g : BlockMap α β) (read : List β → β) (h : Fixed N x) :
    q.convert g read x = (q.prepare g (q.convert g read) x).map read := by
  let f := q.convert g read
  change q.resolve _ _ = (q.prepare g f x).map read
  rw [a.unfold_resolve _ h]
  change ((q.calls x).mapM f).bind (q.writer g read x) = _
  cases e : (q.calls x).mapM f with
  | none =>
    cases t : q.prepare g f x with
    | none => rfl
    | some bs => obtain ⟨_,v⟩ := prepared t;rw [e] at v;contradiction
  | some ys =>
    rw [Option.bind_some,writer]
    apply congrArg (Option.map read)
    apply Table.map_same
    intro d k
    unfold applyBlock
    apply congrArg (fun z : Option (List β) => z.bind (g d))
    apply Table.map_same
    exact fun y j => lookup_map e (List.mem_flatMap.mpr ⟨_,k,j⟩)

variable {supply : α → Prop} {read : List α → α}
theorem Alphabet.valid (a : q.Alphabet N supply read) (h : Fixed N x) :
    q.ValidBlocks supply (q.blocks x) := (a.image _).mpr ⟨x,h,rfl⟩

theorem Alphabet.install (a : q.Alphabet N supply read) {ds : List α} (h : q.ValidBlocks supply ds) :
    Fixed N (read ds) ∧ q.blocks (read ds) = ds := by
  obtain ⟨x,v,rfl⟩ := (a.image _).mp h
  rw [a.back x v];exact ⟨v,rfl⟩

end R5Z.Cantor.Queries
