import R5WLinkPrices

/-! 使用同一个比较程序，在已有键和读取审计之后增补前缀检查。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5WLinkPrices
open R5WInternal R5WHistory R5WCode R5KProgram OneY.PairPTO.ACA R5WPrices
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {n : Nat} (D : Decoder n) {E : Decoder n}

theorem extra_congr (e : E.compare = D.compare) (x : N) :
    (scan E).check R x ↔ (scan D).check R x := by
  have eq : maxima E = maxima D := by
    cases D;cases E
    simp only at e
    subst_vars
    rfl
  simp only [scan,Check,Law,Earlier,Below,Hit,total,R5WPrices.count,keep,e,eq]

theorem render_congr (e : E.compare = D.compare) (x : N) :
    (R5WRender.audit E).check R x ↔ (R5WRender.audit D).check R x := by
  have g : EntryLT R E = EntryLT R D := by funext a b;rw [EntryLT,EntryLT,e]
  simp only [R5WRender.audit,R5WRender.guard,R5WRender.Law,Core,WordLT,e,g]

abbrev extra (D : Decoder n) (Q : Extra n) := (R5WRender.audit D).and
  ((R5WRender.shift n).and ((scan D).and Q))

abbrev checks (D : Decoder n) (Q : Extra n := R5WSiblings.unitCheck n) := R5WKeys.checks D (extra D Q)

variable {D} {T : BitTest (good n)}

theorem joint (c : Certified D T) (l : D.Linear) (Q : Extra n := R5WSiblings.unitCheck n) :
    ∃ E : Decoder n, Certified E T ∧ E.Linear ∧ Verified E (checks E Q) ∧
      E.output = D.output ∧ E.audit = D.audit ∧ E.compare = D.compare ∧
      ∀ k, D.SafeWords k → E.SafeWords k := by
  obtain ⟨E,u,v,w,o,a,b,t⟩ := R5WKeys.joint c l (extra D Q)
  refine ⟨E,u,v,?_,o,a,b,t⟩
  intro M _ _ Y B i ne e
  obtain ⟨z,h⟩ := w B i ne e
  refine ⟨z,fun j g => ?_⟩
  obtain ⟨r,s,q,p,d,f,m,α,β,γ,δ,ε,ζ,η,θ,ι⟩ := h j g
  exact ⟨r,s,q,p,d,f,m,α,β,γ,δ,ε,(render_congr B D b _).mpr ζ,η,(extra_congr B D b _).mpr θ,ι⟩

open OmegaY.PTO.Gap Thin Reduct R5WDescent OneY.PairPTO.ACA.Second Function
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} [LinearOrder (Num V)] [Zero (Num V)]
  (M : RawModel (Tests V)) {d : Num V → Num V} {Q : Extra n}

theorem checked_layers (names : BareRun.Named H) (w : ∀ j, (checks D Q).check M (d j))
    (ad : Admissible H (OldInduction.old H ∘ d))
    (fall : ∀ i j, i < j → R5WInternal.Earlier M (d j) (d i)) :
    R5WKeys.Checked M D ∧ R5WRender.Laws M D ∧ (∀ j, Check M D (d j)) ∧
    (∀ i t x, Rule M i t x) ∧ (∀ j, R5WChanges.Boundary M (d j)) ∧ ∀ j, Q.check M (d j) := by
  have a (j) : (R5WChanges.edge n).check M (d j) ∧ (R5WKeys.extra D).check M (d j) ∧
      (extra D Q).check M (d j) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,y⟩ := w j
    exact y
  exact ⟨R5WKeys.checked M names ad fall (fun j => (a j).2.1),
    R5WRender.laws D M names ad fall (fun j => (a j).2.2.1),fun j => (a j).2.2.2.2.1,
    rules (n := n) M names ad fall (fun j => (a j).2.2.2.1),fun j => (a j).1,fun j => (a j).2.2.2.2.2⟩

theorem checked (names : BareRun.Named H) (w : Verified D (checks D Q))
    (ad : Admissible H (OldInduction.old H ∘ d))
    (fall : ∀ i j, i < j → R5WInternal.Earlier M (d j) (d i)) (mark : ∀ j, Marked M D (d j)) :
    R5WKeys.Checked M D ∧ R5WRender.Laws M D ∧ (∀ j, Check M D (d j)) ∧
    (∀ i t x, Rule M i t x) ∧ (∀ j, R5WChanges.Boundary M (d j)) ∧ ∀ j, Q.check M (d j) := by
  exact checked_layers M names (fun j => w.marked (mark j)) ad fall
end
end R5WLinkPrices
