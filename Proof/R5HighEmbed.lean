import R5HighAuxSolution

/-! 宽二条带的旧序数秩实现末位的 2·ξ+ε。键长 K+1，含 K=0。 -/
set_option autoImplicit false
namespace R5HighEmbed
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef
open R5HighAux.Old (Time)
noncomputable section

def bit (B : Base) (b : Bool) : Ord B := if b then next B.H (zero B.H) else zero B.H

def width (B : Base) : Ord B := next B.H (bit B true)

theorem bit_lt (B : Base) (b : Bool) : bit B b < width B := by
  cases b
  · exact (lt_next B.H _).trans (lt_next B.H _)
  exact lt_next B.H _

theorem bit_strict (B : Base) : StrictMono (bit B) := by
  intro a b h
  cases a <;> cases b <;> first | exact lt_next B.H _ | contradiction

def cut (B : Base) (x : Ord B) (b : Bool) : Ord B :=
  HeadClock.pack B.H (width B) x (bit B b) (bit_lt B b)

theorem cut_lt {B : Base} {x y : Ord B} {a b : Bool}
    (h : x < y ∨ x = y ∧ a < b) : cut B x a < cut B y b :=
  pack_lt B.H _ _ (h.imp_right fun p => ⟨p.1,bit_strict B p.2⟩)

theorem cut_bound (B : Base) (x : Ord B) (b : Bool) :
    x ≤ cut B x b ∧ cut B x b < cut B (next B.H x) false :=
  ⟨pack_grows B.H (bit_lt B false) _,cut_lt (.inl (lt_next B.H x))⟩

def encode (B : Base) (K : ℕ) (p : Lex (Time K B × Bool)) : Time K B :=
  toLex fun i => if i = Fin.last K then cut B (ofLex (ofLex p).1 i) (ofLex p).2
    else ofLex (ofLex p).1 i

variable {B : Base} {K : ℕ}

theorem beforeLast (t : Time K B) (b : Bool) (i : Fin (K+1)) (h : i ≠ Fin.last K) :
    ofLex (encode B K (toLex (t,b))) i = ofLex t i := if_neg h

theorem last (t : Time K B) (b : Bool) :
    ofLex (encode B K (toLex (t,b))) (Fin.last K) = cut B (ofLex t (Fin.last K)) b :=
  if_pos rfl

theorem strict (B : Base) (K : ℕ) : StrictMono (encode B K) := by
  intro p q h
  obtain ⟨⟨t,a⟩,rfl⟩ := toLex.surjective p
  obtain ⟨⟨u,b⟩,rfl⟩ := toLex.surjective q
  rcases Prod.Lex.lt_iff.mp h with l|⟨e,l⟩
  · obtain ⟨i,eq,lt⟩ := l
    refine ⟨i,fun j hj => ?_,?_⟩
    · have ne := (hj.trans_le (Fin.le_last i)).ne
      exact (beforeLast t a j ne).trans ((eq j hj).trans (beforeLast u b j ne).symm)
    change ofLex (encode B K (toLex (t,a))) i < ofLex (encode B K (toLex (u,b))) i
    by_cases z : i = Fin.last K
    · subst i
      rw [last,last]
      exact cut_lt (.inl lt)
    rw [beforeLast _ _ _ z,beforeLast _ _ _ z]
    exact lt
  change t = u at e
  subst u
  refine ⟨Fin.last K,fun j hj => ?_,?_⟩
  · exact (beforeLast t a j hj.ne).trans (beforeLast t b j hj.ne).symm
  change ofLex (encode B K (toLex (t,a))) (Fin.last K) < ofLex (encode B K (toLex (t,b))) (Fin.last K)
  rw [last,last]
  exact cut_lt (.inr ⟨rfl,l⟩)

theorem legal {N R O : Type} [LinearOrder O] {r : ℕ}
    {C : Aux.Frame K (r+1) 2 N R O} {A : SetTree.Arithmetic C.test C.sets}
    {P : R5HighAux.Old.Tables K r} (h : Aux.Good C (R5HighAux.Old.signature P))
    (G : Aux.Copy B.H C A) (d : O) :
    StrictMono (R5HighAux.Old.key h G d ∘ encode B K) ∧
    ∀ p, Monotone (ofLex (R5HighAux.Old.key h G d (encode B K p))) :=
  ⟨(R5HighAux.Old.strict h G d).comp (strict B K),fun _ => R5HighAux.Old.valid h G d _⟩

end
end R5HighEmbed
