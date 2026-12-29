import R5HighAuxMask
import R5HighCutsEvents

/-! 同切两类查询。标签是旧部内的零和一，参数无须额外自由位。 -/
set_option autoImplicit false
namespace R5HighBody
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second HeadClock HeadClock.OldDef
noncomputable section
variable {B : Base} {X : Base → Type} {Γ : Ctx X} {u v : Var X}

def tag (B : Base) (b : Bool) := obj B.H (if b then next B.H (zero B.H) else zero B.H)

def bit (B : Base) (b : Bool) (x : Obj B) := (Image.pair B.H.model (tag B b) x).choose

def flag (B : Base) (a : O B.H) := bit B false (ordObj B a)

def chosen (B : Base) (x : Obj B) := bit B true x

theorem bit_spec (b : Bool) (x : Obj B) : Graph.Pair (part B.V) (bit B b x) (tag B b) x :=
  (Image.pair B.H.model _ _).choose_spec

theorem bit_eq {b c : Bool} {x y : Obj B} : bit B b x = bit B c y ↔ b = c ∧ x = y := by
  constructor
  · intro h
    obtain ⟨l,r⟩ := (bit_spec b x).injective (h.symm ▸ bit_spec c y)
    refine ⟨?_,r⟩
    have ne := (lt_next B.H (zero B.H)).ne
    cases b <;> cases c <;> simp [tag,(obj_inj _).eq_iff,ne,Ne.symm ne] at l ⊢
  rintro ⟨rfl,rfl⟩
  rfl

theorem flag_inj (B : Base) : Function.Injective (flag B) :=
  fun _ _ e => obj_inj B.H (bit_eq.mp e).2

theorem chosen_inj (B : Base) : Function.Injective (chosen B) :=
  fun _ _ e => (bit_eq.mp e).2

theorem disjoint (a : O B.H) (x : Obj B) : flag B a ≠ chosen B x :=
  fun e => Bool.false_ne_true (bit_eq.mp e).1

theorem bit_def (b : Bool) (g : Term Γ u) (h : Term Γ v) :
    Def Γ (fun B z => bit B b (u B z) = v B z) := by
  have t : GraphOf Γ (fun B _ => tag B b) := by
    cases b
    · exact zero_graph _
    exact next_graph (v:=fun B _ => zero B.H) (zero_graph _)
  refine (t.bind (R:=fun B z a => Graph.Pair (part B.V) (v B z) a (u B z))
    (fun _ m _ w => Def.pair (m h) w (m g))).congr ?_
  exact fun B z => ⟨Image.pair_unique B.H.model (bit_spec b _),fun e => e ▸ bit_spec b _⟩

theorem bit_graph (b : Bool) (g : Term Γ u) : GraphOf Γ (fun B z => bit B b (u B z)) :=
  bit_def b g.fst (Term.snd _)

end
end R5HighBody
