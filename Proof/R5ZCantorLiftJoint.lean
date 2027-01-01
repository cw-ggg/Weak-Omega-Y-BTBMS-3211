import R5ZCantorLiftLayer
/-! Comparing two upper words in the union of their two directories.
    The right hand side need not have a real preimage yet. -/
set_option autoImplicit false
namespace R5Z.Cantor.Queries.LiftRun
open Named (Books heads values mapAt)
variable {α β : Type} [LinearOrder α] [LinearOrder β]

def unionBook (b c : Books α α) : Books α α :=
  ⟨((b.high ++ c.high).insertionSort (· ≤ ·)).dedup,((b.old ++ c.old).insertionSort (· ≤ ·)).dedup⟩

def slot (b c : Books α α) (i : ℕ) : Option ℕ :=
  if i < b.old.length then b.old[i]?.bind (Table.number c.old)
  else (b.high[i-b.old.length]?.bind (Table.number c.high)).map (c.old.length + ·)

def reprice (F : Face α) (b c : Books α α) (x : α) :=
  ((F.c.index x).bind (slot b c)).map F.c.tag

def JointLT (F : Face α) (b : Books α α) (w : List α) (c : Books α α) (v : List α) :=
  ∃ u t, w.mapM (F.rename (reprice F b (unionBook b c))) = some u ∧
    v.mapM (F.rename (reprice F c (unionBook b c))) = some t ∧ u < t

structure ImageOrder (A : LiftRun α) (F : Face α) (N : Names α) (S : α → Prop) : Prop where
  compare : ∀ x y, F.real x → F.real y → ∀ b w c v, A.raise x = some (b,w) →
    A.raise y = some (c,v) → (x < y ↔ JointLT F b w c v)
  image : ∀ c v, A.Cover N S F.real c v → (A.Lands F.real c v ↔
    ∀ h ∈ c.high, ∃ b w, A.raise h = some (b,w) ∧ JointLT F b w c v)

structure RenameTree (A : LiftRun α) (F : Face α) (N : Names α) (S : α → Prop) : Prop where
  run : ∀ x, S x → ∀ k, On N N k (A.site.q.support x) →
    ∃ y, F.rename k x = some y ∧ S y ∧
      mapAt (F.rename k) (A.site.c.rename k) (A.site.size x) (A.site.tree x) = some (A.site.tree y)
end R5Z.Cantor.Queries.LiftRun
