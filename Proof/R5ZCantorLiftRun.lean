import R5ZCantorHeadNative
/-! A single non-stable head step of convert.cpp. Finite transport calls head
    directly, preserving the actual finite labels in all tails. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries
open Named (Books mapAt heads)

structure LiftRun (α : Type) where
  site : Site α
  raise : α → Option (Books α α × List α)
  lower : Books α α → List α → Option α
  stable : α → Bool
  budget : α → ℕ

namespace LiftRun
variable {α β : Type} {A : LiftRun α} {D : LiftRun β} {f g : α → Option β}
variable {b : Books α α} {w : List α} {d : α}

def finite (A : LiftRun α) (D : LiftRun β) (f : α → Option β) (x : α) : Option β :=
  (mapAt f (A.site.c.changeSmall D.site.c) (A.site.size x) (A.site.tree x)).map
    (D.site.pack (A.site.size x))

def transfer (A : LiftRun α) (D : LiftRun β) (f : α → Option β)
    (b : Books α α) (w : List α) : Option (Books β β × List β) := do
  let old ← b.old.mapM (A.site.c.moveSmall D.site.c)
  let high ← b.high.mapM f
  let word ← w.mapM (A.finite D f)
  return (⟨high,old⟩,word)

def act (A : LiftRun α) (D : LiftRun β) (f : α → Option β) (b : Books α α) (w : List α) :=
  (A.transfer D f b w).bind fun u => D.lower u.1 u.2

def step (A : LiftRun α) (D : LiftRun β) (resolve f : α → Option β) (x : α) : Option β :=
  if A.stable x then (resolve x).filter D.stable
  else (A.raise x).bind fun l => A.act D f l.1 l.2

def run (A : LiftRun α) (D : LiftRun β) (resolve : α → Option β) : ℕ → α → Option β :=
  Nat.rec (motive:=fun _ => α → Option β) (fun _ => none) (fun _ => A.step D resolve)

def head (A : LiftRun α) (D : LiftRun β) (resolve : α → Option β) (x : α) :=
  A.run D resolve (A.budget x + 1) x

def Calls (A : LiftRun α) (b : Books α α) (w : List α) (h : α) :=
  h ∈ b.high ∨ ∃ d ∈ w, h ∈ heads (A.site.tree d)

theorem same {s : Named α α} {k : α → Option β} {n : ℕ}
    (e : ∀ h ∈ heads s, f h = g h) : mapAt f k n s = mapAt g k n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases s with
    | tail => rfl
    | node h a t =>
      change ∀ i ∈ h :: (heads a ++ heads t), _ at e
      rw [List.forall_mem_cons,List.forall_mem_append] at e
      change Named.mapStep f k (mapAt f k n) (.node h a t) = Named.mapStep g k (mapAt g k n) (.node h a t)
      rw [Named.mapStep,Named.mapStep,e.1,ih e.2.1,ih e.2.2]

theorem act_eq (i : ∀ h, A.Calls b w h → f h = g h) : A.act D f b w = A.act D g b w := by
  have s : b.high.mapM f = b.high.mapM g := Table.map_same fun h m => i h (.inl m)
  have t : w.mapM (A.finite D f) = w.mapM (A.finite D g) := by
    apply Table.map_same
    intro x l
    unfold finite
    rw [same (g:=g) (fun h k => i h (.inr ⟨x,l,k⟩))]
  rw [act,act,transfer,transfer,s,t]

structure Declines (A : LiftRun α) (H : α → Prop) : Prop where
  raise : ∀ d, H d → A.stable d = false → ∃ b w, A.raise d = some (b,w)
  drop : ∀ d, H d → A.stable d = false → ∀ b w, A.raise d = some (b,w) →
    ∀ h, A.Calls b w h → H h ∧ A.budget h < A.budget d
end LiftRun
end R5Z.Cantor.Queries
