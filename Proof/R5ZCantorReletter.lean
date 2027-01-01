import R5ZCantorQueryNative
/-! Same-side changes of the actual names of one or two real heads. -/
set_option autoImplicit false
namespace R5Z.Cantor.Queries
variable {α : Type}

structure Reletter [LinearOrder α] (q : Queries α) (N : Names α) (H : α → Prop)
    (rename : (α → Option α) → α → Option α) : Prop where
  valid : ∀ d, H d → Table.Valid N.score (q.support d)
  run : ∀ d, H d → ∀ f, On N N f (q.support d) →
    ∃ y, rename f d = some y ∧ H y ∧ (q.support d).mapM f = some (q.support y)
  strict : ∀ d e, H d → H e → d < e → ∀ f, On N N f (q.support d ++ q.support e) →
    ∀ a b, rename f d = some a → rename f e = some b → a < b
  identity : ∀ d, H d → ∀ f, (∀ x ∈ q.support d, f x = some x) → rename f d = some d
  compose : ∀ d, H d → ∀ f, On N N f (q.support d) → ∀ a, rename f d = some a →
    ∀ k, On N N k (q.support a) → ∀ b, rename k a = some b →
    ∀ l, (∀ x ∈ q.support d, (f x).bind k = l x) → rename l d = some b
end R5Z.Cantor.Queries
