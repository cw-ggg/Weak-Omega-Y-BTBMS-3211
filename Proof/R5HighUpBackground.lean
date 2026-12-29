import OneYTruth.Gap.Exact

/-! 对任意有限签名取两种背景。只依赖 Plain，并不要求本签名有旧脚本的两行方程。 -/
set_option autoImplicit false
namespace R5HighUp
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux
open Thin Reduct Uniform HeadClock HeadClock.OldDef HeadClock.OldDef.Hist
open SetTree.Build.Relative
open Thin.HeadClock.NameEval
noncomputable section
variable {K r p : ℕ} {N R O : Type} [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]
  {C : Frame K r p N R O} {D : SetTree.Arithmetic C.test C.sets}

omit [Nonempty N] [Nonempty R] in
theorem hc_formula (g : Plain C) : Class (B:=C) (@HC _ _ _ D) :=
  fun v => arithmetic g (hc_property v)

def oldClass (g : Plain C) (D : SetTree.Arithmetic C.test C.sets) : Tower.HeadClass C D where
  M := HC
  formula := hc_formula g
  trans _ u _ t := u.down t
  omega := omega_hc D
  model := head D

theorem oldRange (g : Plain C) (h : Tall D) :
    let L := oldClass g D
    ∀ x, SetTree.Build.L x ↔ ∃ y, (L.inside g).j y = x := by
  intro L x
  rw [← h.class_eq]
  constructor
  · intro t
    have z : L.M x := t
    exact ⟨L.copy (L.height g) ⟨x,z⟩,by simp [Tower.HeadClass.inside]⟩
  rintro ⟨y,rfl⟩
  exact ((L.copy (L.height g)).symm y).property

theorem oldFacts (g : Plain C) (h : Tall D) :
    let L := oldClass g D
    let V := L.rel g
    Constructible Truth.checks (part V) ∧ Graph.Choice (part V) ∧ Graph.HC (part V) ∧
    (¬∃ f, Graph.Surj V f (L.head g).omega (L.head g).height) ∧
    Nonempty (RankTransfer.Placement (L.head g) C.test C.sets) := by
  intro L V
  let e := L.copy (L.height g)
  let m := L.faithful (L.height g)
  let w : Subtype L.M := ⟨_,L.omega⟩
  exact ⟨iso_vl e m w (constructible D),iso_ac e m w (head_choice D),
    iso_hc e m (head_hc D) (L.tag _),L.noEnum g h,⟨(L.inside g).placement g⟩⟩

def copySecond (g : Plain C) {a b : SetTree.Obj D}
    (s : SecondCase.Data a b) : Copy s.head C D where
  j x := x.val.val
  injective := fun _ _ e => Subtype.ext (Subtype.ext e)
  faithful _ _ := Iff.rfl
  down z y l := ⟨SecondCase.copy _ _ ⟨z,HC.down y.property l⟩,rfl⟩
  omega := rfl
  range := by
    have e : Set.range (fun x : Old (SecondCase.rel a b) => x.val.val) = {x | HC x} := by
      ext x
      exact ⟨fun ⟨y,r⟩ => r ▸ y.property,fun t => ⟨SecondCase.copy _ _ ⟨x,t⟩,rfl⟩⟩
    rw [e]
    intro X Γ f v
    exact hc_formula (D := D) g v

/-- 有首个非 HC 序数时，得到任意指定外部维数的薄模型。 -/
theorem firstModel (g : Plain C) {a : SetTree.Obj D} (h : First a) (i : ℕ) :
    ∃ (U : Type) (V : ℕ → U → U → Prop) (M : Thin.Model true i V),
      Nonempty (RankTransfer.Placement M.toHeadData C.test C.sets) := by
  obtain ⟨b,l,e,_⟩ := h.boundary
  let s : SecondCase.Data a b := ⟨h,l,e⟩
  let B : Base := ⟨_,_,s.head⟩
  have el : Elementary (Schedule.process i) := Schedule.elementary i
  exact Schedule.promotes i B (SecondCase.Data.vl a b) (SecondCase.Data.choice a b)
    (SecondCase.Data.hc a b) s.no ((copySecond g s).placement g)
    (s.solves i (Schedule.process i B) (el.step B))

end
end R5HighUp
