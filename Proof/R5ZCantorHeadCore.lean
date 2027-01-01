import R5ZCantorShrink
/-! The finite-name head operation. The input table may have holes, and only
    its actual names, in increasing order, may occur in the output. -/
set_option autoImplicit false
namespace R5Z.Cantor.Queries
variable {α β : Type}

structure Face (α : Type) where
  q : Queries α
  c : Codec α
  real : α → Prop
  rename : Relabel α

namespace Face

def Fin (A : Face α) (d : α) := A.real d ∧ Tagged A.c (A.q.support d)

def dense [LinearOrder α] (A : Face α) := A.q.shrink A.c A.rename

structure Model [LinearOrder α] (A : Face α) (N : Names α) : Prop where
  ready : A.c.Ready N
  law : Reletter A.q N A.real A.rename

structure Core [LinearOrder α] [LinearOrder β] (A : Face α) (B : Face β) (g : α → Option β) : Prop where
  out : ∀ d, A.Fin d → ∃ y, g d = some y ∧ B.real y ∧
    (A.q.support d).mapM (A.c.moveSmall B.c) = some (B.q.support y)
  strict : ∀ d e, A.Fin d → A.Fin e → d < e → ∀ a b, g d = some a → g e = some b → a < b

def Natural [LinearOrder α] [LinearOrder β] (A : Face α) (B : Face β) (g : α → Option β) :=
  ∀ d, A.Fin d → ∀ y, g d = some y → (A.dense d).bind g = B.dense y

def Undo (A : Face α) (g : α → Option β) (j : β → Option α) :=
  ∀ d, A.Fin d → ∀ y, g d = some y → j y = some d

def alphabet [LinearOrder α] (A : Face α) (B : Face β) (g : α → Option β) : BlockMap α β :=
  fun d ys => ((A.dense d).bind g).bind (B.rename (B.c.high ys))

end Face
end R5Z.Cantor.Queries
