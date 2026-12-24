import LetterBridge

/-! Interface between the preparation in §4 and the final ordinary copy in §5. -/
set_option autoImplicit false
namespace R4Splice
open TBMS.Native TBMSY.BTBMS.NER LetterHeight LetterBridge
open WeakE (Segment)
open WeakE.Cover (Key Bounded code Reach Shape Control)

/-- Before the ordinary step it suffices to preserve a local first head.
The rest of the path, if any, is still in the original expression. -/
def Preserves (D : Nat) (X : Segment) (x c : Nat) (β : List Letter) (Q : Row) : Prop :=
  ∀ p (q : Key D), c ≤ p → Bounded q p → code q < β → Reach X q x p →
    ∃ j, Qualifies Q j (code q) ∧ (j = p ∨ Reach X q j p)

def bare (base : Expr) (x c : Nat) (Q : Row) :=
  base.snoc ((physical x Q).snoc (c+1) .nil)

/-- In particular the same bare control must work for all positive indices. -/
def Prepared (D : Nat) (X : Segment) (x c : Nat) (β : List Letter) : Prop :=
  ∃ (base : Expr) (last : Column) (Q : Row), X.val = base.snoc last ∧
    Readable x Q ∧ (∃ P a, Q = P ++ [(c,a)]) ∧ Preserves D X x c β Q ∧
    Relation.ReflTransGen Raw.Step (bare base x c Q) X.val ∧ ExprLt (bare base x c Q) X.val

def Prepare (D : Nat) : Prop :=
  ∀ (X : Segment) (x c : Nat) (β : List Letter), Shape X → X.val.columns.length = x+1 →
    c < x → Control X x c β → Prepared D X x c β

end R4Splice
