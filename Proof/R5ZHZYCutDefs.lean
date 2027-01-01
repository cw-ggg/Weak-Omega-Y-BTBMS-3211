import R4AdjacentGenerated
import R4PrefixArchive
import R4LowerPath
import R4SpliceBlocks

/-! 零基外列、父号、动态下标。物理列在 Raw 层转为一基。 -/
set_option autoImplicit false
namespace R5ZHZYCut
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw WordPrice

abbrev Letter := WithBot LetterHeight.Letter
abbrev Word := List Letter
abbrev Row := List (ℕ × Letter)
def e : Letter := ⊥
def w : Letter := ↑(⊥ : LetterHeight.Letter)
def d (q : ℕ) : Letter := ↑(LetterHeight.atom 0 q)
def S : Letter := ↑(LetterHeight.atom 0 ⊤)
def dyn (i q : ℕ) : Word := List.replicate i S ++ [d q]
def high (m r : ℕ) : Word := List.replicate m S ++ List.replicate r e
def Key (x : ℕ) (v : Word) : Prop :=
  (∃ i q r, q < x ∧ v = dyn i q ++ List.replicate r e) ∨
  (∃ m r, 0 < m ∧ v = high m r)

def move (c t : ℕ) : Letter → Letter := WithBot.map (LetterHeight.move c t)
def slide (x c b : ℕ) := bump c (b*(x-c))
def rename (x c b : ℕ) (v : Word) := v.map (move c (b*(x-c)))
def height (u : ℕ) : Letter → Expr := WithBot.recBotCoe .nil (LetterHeight.height u)
def entry (u : ℕ) (h : ℕ × Letter) : Entry := (h.1+1, height u h.2)
def physical (u : ℕ) (s : Row) := Column.ofEntries (s.map (entry u))
def letters (s : Row) := s.map Prod.snd
def price (s : Row) := ν (letters s)
def bound (s : Row) (i : ℕ) := price (s.take i)
def Valid (u : ℕ) (a : Letter) := a ≤ S ∧ WithBot.recBotCoe True (LetterHeight.Legal u) a
def Good (u : ℕ) (s : Row) := ∀ h ∈ s, h.1 < u ∧ Valid u h.2
def Front (u : ℕ) (s : Row) := u = 0 ∨ ∃ p a t, s = (p,a)::t ∧ p+1 = u ∧ e < a
structure Read (u : ℕ) (s : Row) : Prop where
  good : Good u s
  front : Front u s

def Shape (E : Expr) := ∀ u C, E.columns[u]? = some C → ∃ s, Read u s ∧ C = physical u s
def Hit (s : Row) (v : Word) (p : ℕ) := ∃ i, ∃ hi : i < s.length, s[i].1 = p ∧ v ≤ bound s (i+1)
def Hop (E : Expr) (v : Word) (u p : ℕ) := ∃ s, Read u s ∧ E.columns[u]? = some (physical u s) ∧ Hit s v p
abbrev Path (E : Expr) (v : Word) := Relation.ReflTransGen (Hop E v)

structure Result (E : Expr) (x c n : ℕ) (β : Word) (F : Expr) : Prop where
  down : Relation.TransGen Raw.Step F E
  shape : Shape F
  len : F.columns.length = x + n*(x-c)
  copy : ∀ b, b ≤ n → ∀ u, u < x → ∀ v p, Path E v u p →
    Path F (rename x c b v) (slide x c b u) (slide x c b p)
  low : ∀ b, b < n → ∀ v, Key x v → v < β → ∀ p, Path E v x p →
    Path F (rename x c b v) (slide x c b x) (slide x c b p)

end R5ZHZYCut
