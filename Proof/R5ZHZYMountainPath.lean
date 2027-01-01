import R5ZHZYMountainTrace
import R5PointAnchorLink
import R4AdjacentGenerated
/-! 实际普通列上按弱降前缀边界读取阈值路径。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZHZYMountain
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw WordPrice
open R5WReselectReview (Cut)
open R5PointAnchor (code gen code_lt)
open R5TriProbe (R)

abbrev Letter := WithBot LetterHeight.Letter
abbrev Word := List Letter
abbrev Row := List (ℕ × Letter)
def e : Letter := ⊥
def d (q : ℕ) : Letter := ↑(LetterHeight.atom 0 q)
def S : Letter := ↑(LetterHeight.atom 0 ⊤)
def dyn (i q : ℕ) : Word := List.replicate i S ++ [d q]
def high (m r : ℕ) : Word := List.replicate m S ++ List.replicate r e
def key (m i q r : ℕ) : Word := if i < m then dyn i q else high m r

def rename (x c b : ℕ) (w : Word) : Word := w.map (WithBot.map (LetterHeight.move c (b*(x-c))))
def entry (u : ℕ) (h : ℕ × Letter) : Entry :=
  (h.1+1,WithBot.recBotCoe .nil (LetterHeight.height u) h.2)
def physical (u : ℕ) (s : Row) := Column.ofEntries (s.map (entry u))
def valid (u : ℕ) (a : Letter) : Prop := a ≤ S ∧ WithBot.recBotCoe True (LetterHeight.Legal u) a
def readable (u : ℕ) (s : Row) : Prop :=
  (∀ h ∈ s, h.1 < u ∧ valid u h.2) ∧ (u = 0 ∨ ∃ p a t, s = (p,a)::t ∧ p+1 = u ∧ e < a)
def Shape (E : Expr) := ∀ u C, E.columns[u]? = some C → ∃ s, readable u s ∧ C = physical u s
def Hit (s : Row) (w : Word) (p : ℕ) := ∃ i, ∃ hi : i < s.length,
  s[i].1 = p ∧ w ≤ ν ((s.take (i+1)).map Prod.snd)
def Hop (E : Expr) (w : Word) (u p : ℕ) := ∃ s, readable u s ∧
  E.columns[u]? = some (physical u s) ∧ Hit s w p
abbrev Path (E : Expr) (w : Word) := Relation.ReflTransGen (Hop E w)

def Allowed (x : ℕ) (w : Word) := (∃ i q, q < x ∧ w = dyn i q) ∨ (∃ m r, 0 < m ∧ w = high m r)

/-- 本文唯一普通切割前提。只约束普通物理图上的有限步和路径。 -/
def CutLaw : Prop := ∀ {E : Expr} {x c n : ℕ} {β : Word}, Generated E → Shape E →
  E.columns.length = x+1 → c < x → Allowed x β → Path E β x c → 0 < n →
  ∃ F, Relation.TransGen Raw.Step F E ∧ Shape F ∧ F.columns.length = x+n*(x-c) ∧
    (∀ b, b ≤ n → ∀ u, u < x → ∀ w p, Path E w u p →
      Path F (rename x c b w) (move c x b u) (move c x b p)) ∧
    (∀ b, b < n → ∀ w, Allowed x w → w < β → ∀ p, Path E w x p →
      Path F (rename x c b w) (move c x b x) (move c x b p))

variable {x c n i j m u v p q r t : ℕ} {E F : Expr} {w z : Word}
theorem weaken (h : Path E w u p) (l : z ≤ w) : Path E z u p := by
  induction h with
  | refl => exact .refl
  | tail _ a ih =>
    obtain ⟨s,g,h,i,b,e,t⟩ := a
    exact ih.tail ⟨s,g,h,i,b,e,l.trans t⟩

theorem stay (h : Path E w u p) (l : u < x) : p < x ∧
    Path (Expr.ofColumns (E.columns.take x)) w u p := by
  induction h with
  | refl => exact ⟨l,.refl⟩
  | tail _ a ih =>
    obtain ⟨s,g,h,i,b,e,t⟩ := a
    refine ⟨?_,ih.2.tail ⟨s,g,?_,i,b,e,t⟩⟩
    · rw [←e]; exact ((g.1 _ (List.getElem_mem b)).1).trans ih.1
    rw [TBMSY.Band.list_columns,List.getElem?_take_of_lt ih.1,h]

theorem descent {B : Cut} (h : Relation.TransGen Raw.Step F (code B)) :
    ∃ D : Cut, code D = F ∧ R D < R B := by
  obtain ⟨D,g,_⟩ := R5PointAnchor.of_path (x:=B) h.to_reflTransGen
  refine ⟨D,g,code_lt.mpr ?_⟩
  rw [g]; exact R5WCode.path_lt h (gen B)

theorem trim {B : Cut} (hi : Shape (code B)) (l : (code B).columns.length = x+1) :
    ∃ D : Cut, R D < R B ∧ Shape (code D) ∧ (code D).columns.length = x ∧
      ∀ w u p, u < x → Path (code B) w u p → Path (code D) w u p := by
  let E := Expr.ofColumns ((code B).columns.take x)
  have ec : E.columns = (code B).columns.take x := TBMSY.Band.list_columns _
  have len : E.columns.length = x := by rw [ec,List.length_take,l]; omega
  have a : R4Prefix.AtomPrefix E (code B) := .columns (by rw [ec]; exact List.take_prefix ..)
  have ne : E ≠ code B := fun e => by rw [e,l] at len; omega
  obtain ⟨D,g,_⟩ := R5PointAnchor.of_path (x:=B) (R4Prefix.Archive.atom (gen B) a)
  refine ⟨D,code_lt.mpr (by rw [g]; exact (R4Prefix.Archive.proper (gen B) a ne).2.1),?_⟩
  rw [g]
  refine ⟨?_,len,fun _ _ _ t h => (stay h t).2⟩
  intro v C h
  have lt := (List.getElem?_eq_some_iff.mp h).1
  rw [len] at lt
  rw [ec,List.getElem?_take_of_lt lt] at h
  exact hi _ _ h
end R5ZHZYMountain
