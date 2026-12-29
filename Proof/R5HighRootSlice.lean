import R5HighRootFirst

/-! 第一切可直接按全原池计算命中。所有正名的依赖只访问严格早名。 -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8000
namespace R5HighRoot
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R4Forest R5WDescent R5WInternal R5WCode R5WBranches R5WFreeze R5HighCuts
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A B K : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {m : Nat} {D : Decoder m} {d : Num V → Num V} {A₀ : Raw (Tests V)}
  [LinearOrder A] [LinearOrder B] [LinearOrder K]

namespace Request
variable (X : Request R H D d A₀) (k : Keys V K)

def slice : Slice H where
  prior _ := True
  seed := X.inputs.hit (X.raw k) ↑(zero H)
  hit a := X.inputs.hit (X.raw k) ↑a
  short a x := (X.raw k).name x < ↑a ∧ ∀ j b, Slot R H x j b → b < a
  down _ _ _ l h := WithBot.coe_lt_coe.mp (X.inputs.name h ▸ l.1)
  same _ _ _ h j := WithBot.coe_injective ((X.inputs.name h).symm.trans (X.inputs.name j))

theorem hit_mem {x : Old V} {a : Label H} (h : X.inputs.hit (X.raw k) a x) :
    (X.raw k).member x := by
  let P := X.inputs
  let Z := X.raw k
  letI := numOrder H
  letI := numBot (H := H) P.h
  obtain ⟨_,t,rfl⟩ := R5WChoose.hit_bad P.h P.p Z a x P.D h
  exact (t.2.1 _).1

theorem parent {x : Old V} (h : (X.slice k).selected x) :
    ∃ a y, R5WCrossStep.Child R H a y x ∧ ((a = zero H ∧ ∃ i, X.u i = y) ∨
      (zero H < a ∧ (X.slice k).selected y ∧ R5WChanges.Ticket H a y ∧
        (X.raw k).name y < ↑a ∧ ∀ j b, Slot R H y j b → b < a)) := by
  rcases h with h|⟨a,q,h⟩
  · obtain ⟨b,y,s,c⟩ := X.hit_mem k h
    have e : b = zero H := WithBot.coe_injective ((X.signed k c).symm.trans (X.inputs.name h))
    exact ⟨b,y,c,.inl (s.resolve_right fun u => u.1.ne e.symm)⟩
  obtain ⟨b,y,s,c⟩ := X.hit_mem k h
  obtain rfl : b = a := WithBot.coe_injective ((X.signed k c).symm.trans (X.inputs.name h))
  obtain ⟨pos,_,g,issue,_,moms⟩ := ((X.slice k).solved _).mp q
  obtain ⟨_,f,t,_,i,u⟩ := s.resolve_left (fun j => pos.ne j.1.symm)
  obtain rfl := issued_unique issue t
  exact ⟨b,y,c,.inr ⟨pos,(moms i y u).1,⟨_,issue,i,u⟩,(moms i y u).2⟩⟩

variable {E : Type} [LinearOrder E] {F : E → Fibre H K (O H)} {f : E}

theorem event {β : E → Label H} {marks : O H → E → Prop}
    (bot : ∀ e, ¬ e < f) (raw : F f = X.raw k) (base : β f = ↑(zero H)) :
    X.inputs.event F β marks f = X.slice k := by
  have prior : (fun a => ∀ u, u < f → marks a u) = (fun _ => True) :=
    funext fun _ => propext ⟨fun _ => trivial,fun _ u h => (bot u h).elim⟩
  unfold Inputs.event slice
  simp only [raw,base,prior]
  rfl

omit [LinearOrder E] in
theorem seedOf {ord : R5WKeys.TextOrder R H A} {P : R5WKeys.Parts H A B}
    (s : R5WKeys.Checked R D) (c : R5WKeys.Complete R ord P) (r : R5WKeys.Reads R P k)
    (raw : F f = X.raw k) : R5HighPay.Seed X.inputs F f := by
  obtain ⟨v,h⟩ := X.candidate k s c r
  unfold R5HighPay.Seed
  rw [raw]
  exact ⟨_,v,h⟩

theorem least {ord : R5WKeys.TextOrder R H A} {P : R5WKeys.Parts H A B}
    (s : R5WKeys.Checked R D) (c : R5WKeys.Complete R ord P) (r : R5WKeys.Reads R P k) :
    let Z := X.raw k
    let Q := X.inputs
    letI := numOrder H
    letI := numBot (H := H) Q.h
    Z.leastBad Q.D ↑(zero H) := by
  obtain ⟨v,h⟩ := X.candidate k s c r
  have low {x : Old V} := X.floor k (x := x)
  intro Z Q
  letI := numOrder H
  letI := numBot (H := H) Q.h
  refine ⟨⟨v ⊥,v,h,rfl⟩,?_⟩
  rintro a _ ⟨w,t,rfl⟩
  exact (low (t.2.1 ⊥).1).trans_eq (t.2.1 ⊥).2

end Request

/-- 实际首切的后缀比较和正文比较可在给定头部上同时取得。 -/
theorem render (R : RawModel (Tests V)) (names : BareRun.Named H) :
    ∃ (A B K : Type) (_ : LinearOrder A) (_ : LinearOrder B) (_ : LinearOrder K)
      (ord : R5WKeys.TextOrder R H A) (P : R5WKeys.Parts H A B)
      (s : R5WRender.Scale R ord K) (k : Keys V (WithBot K)),
      R5WKeys.Complete R ord P ∧ R5WKeys.Reads R P k ∧
      (∀ x i, k.value x i = ↑(s.value (x,.cut i))) ∧ Safe.LocalKey H k := by
  obtain ⟨A,_,⟨d⟩⟩ := R5WKeys.order R names
  obtain ⟨B,b,P,c⟩ := R5WKeys.parts R names (R5WPrices.restrictText d)
  obtain ⟨K,o,⟨s⟩⟩ := R5WRender.scale R (R5WPrices.restrictText d) names
  obtain ⟨k,r,value,key⟩ := R5WRender.keys c s names
  exact ⟨_,B,K,_,b,o,_,P,s,k,c,r,value,key⟩
end
end R5HighRoot
