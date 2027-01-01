import R5ZCantorAlphabet
/-! Use the actual CNF and expansion procedures on the two native domains. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Cantor.Codec
open R5Z.Cantor.Small (limit)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Translator (Translation)
open BTBMS (Forest)
open Roots (raw)
open Weak (Word)
open Ordinal hiding zero
open scoped Ordinal

variable (f : Translation)

theorem forward_ordinal : Keeps Y B f.toOrdinary := fun _ _ g => scores (f.sound g)

theorem reverse_ordinal : Keeps B Y f.toWeak := fun _ _ g => (scores (f.sound ((f.inverse _ _).mpr g))).symm

theorem forward (w : Word) : words.move forests f.toOrdinary w = Direct.forward f w := rfl

theorem reverse (z : Forest) : forests.move words f.toWeak z = Direct.backward f z := rfl

variable {xs : List Word} {ys : List Forest}

theorem both (n : Native Y xs) (g : xs.mapM (Direct.forward f) = some ys) :
    Native B ys ∧ ys.mapM (Direct.backward f) = some xs ∧
    (words.directory xs).mapM f.toOrdinary = some (forests.directory ys) ∧
    (forests.directory ys).mapM f.toWeak = some (words.directory xs) := by
  have p := word_ready.target forest_ready n (forward_ordinal f) g
  have q : ys.mapM (Direct.backward f) = some xs := by
    apply Table.reverse_map g
    intro x m y h
    obtain ⟨a,rfl⟩ := n x m
    exact words_ok.replay forests_ok (forward_ordinal f) h (fun _ _ v => (f.inverse _ _).mp v)
  exact ⟨p,q,word_ready.aligned forest_ready n (forward_ordinal f) g,
    forest_ready.aligned word_ready p (reverse_ordinal f) q⟩

/-- Renumber, build on the other side, restore with the table of translated leaves. -/
def fill {α β : Type} [LinearOrder α] (C : Codec α) (D : Codec β)
    (w : List α) (bs : List β) (x : α) : Option β :=
  (C.realizeIn D w x).bind (D.rename (D.high bs))

def transport {α β : Type} [LinearOrder α] (C : Codec α) (D : Codec β)
    (g : α → Option β) (us : List α) : Option (List β) := do
  let w := C.directory us
  let bs ← w.mapM g
  us.mapM (C.fill D w bs)

theorem transport_eq {α β : Type} [LinearOrder α] [LinearOrder β]
    {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
    {us : List α} {g : α → Option β} (p : C.Ready N) (q : D.Ready M)
    (n : Native N us) (k : Keeps N M g) :
    C.transport D g us = us.mapM (C.move D g) := by
  change ((C.directory us).mapM g).bind (fun bs => us.mapM (C.fill D (C.directory us) bs)) = _
  cases h : us.mapM (C.move D g) with
  | none =>
    cases e : (C.directory us).mapM g with
    | none => rfl
    | some v =>
      obtain ⟨_,u⟩ := (move_iff (D:=D)).mpr ⟨_,e⟩
      rw [h] at u;contradiction
  | some vs =>
    rw [p.aligned q n k h,Option.bind_some]
    apply Table.map_iff.mpr
    obtain ⟨l,v⟩ := List.forall₂_iff_get.mp (Table.map_iff.mp h)
    apply List.forall₂_iff_get.mpr
    refine ⟨l,fun i a b => ?_⟩
    exact p.restore_one q n k h (List.getElem_mem a) (v i a b)

theorem toB (n : Native Y xs) : words.transport forests f.toOrdinary xs = xs.mapM (Direct.forward f) :=
  transport_eq word_ready forest_ready n (forward_ordinal f)

theorem toY (n : Native B ys) : forests.transport words f.toWeak ys = ys.mapM (Direct.backward f) :=
  transport_eq forest_ready word_ready n (reverse_ordinal f)

theorem recovered (n : Native Y xs) (g : words.transport forests f.toOrdinary xs = some ys) :
    forests.transport words f.toWeak ys = some xs := by
  rw [toB f n] at g
  obtain ⟨p,v,_⟩ := both f n g
  rw [toY f p,v]

end R5Z.Cantor.Codec
