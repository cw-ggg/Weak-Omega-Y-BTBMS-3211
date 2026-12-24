import R4SearchCompare

/-! The only native input needed by the preparatory search is a path that
    truncates the row at a selected head and writes a smaller descending word. -/
set_option autoImplicit false
namespace WeakE.Cover.Search
open WordPrice LetterBridge TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open LetterHeight (Row letters physical)

def WriteAt : Prop :=
  ∀ (Z : Segment) (b : Expr) (x : Nat) (s : Row) (i : Nat) (hi : i < s.length) (v : List Letter),
    Shape Z → b.columns.length = x → Z.val = b.snoc (physical x s) → Readable x s →
    v ≠ [] → Desc v → (∀ z ∈ v, z < s[i].2 ∧ Valid x z) →
    Relation.ReflTransGen Raw.Step
      (bareEnd b x s[i].1 (writeRow (s.take i) s[i].1 v)) Z.val

structure Prepared (D : Nat) (X : Segment) (x c : Nat) (β : List Letter) (b : Expr) (Q : Row) : Prop
    extends Base X x b where
  read : Readable x Q
  ne : Q ≠ []
  last : EndsAt Q c
  small : ν (letters Q) < β
  high : ∀ p (q : Key D), Request X x c β p q → code q < ν (letters Q)
  low : Low D X x c β Q
  path : Relation.ReflTransGen Raw.Step (bareEnd b x c Q) X.val
  safe : Safe X b x Q

def CanPrepare (D : Nat) : Prop :=
  ∀ (X : Segment) (x c : Nat) (β : List Letter), Shape X → X.val.columns.length = x + 1 →
    c < x → Control X x c β → ∃ b Q, Prepared D X x c β b Q

end WeakE.Cover.Search
