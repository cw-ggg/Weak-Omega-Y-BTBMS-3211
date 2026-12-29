import R5HighReadbackData
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 10000
namespace R5HighReadback
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches
open R5WFreeze hiding Child Step push_load zero_load inherit_slots
open R5WCrossStep (Below Valid)
open R5WTerminal (Has Chain Inherit lenAt kid Output markHigh)
noncomputable section
variable {U K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} [LinearOrder K]
  {x y r t f : Old V} {z w i j : Num V} {a b : O H}
  {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V} {A₀ : Raw (Tests V)}
  (M : R5HighRoot.Request R H A d A₀) (keys : Keys V K)


open R5HighSend
open R5WCrossStep (Child Step push_load zero_load inherit_slots)

/-- 尚未要求此子项自己被选中，只有签发名必须在首切可用。 -/
def Live (x : Old V) := ∃ b r, (R5WCrossStep.origin R M.names M.ad).source b r ∧
    (b = zero H ∨ (M.slice keys).kept b) ∧ Child R H b r x

theorem live_def : Def V {old} (Live M keys) := by
  refine exOrd ?_
  intro Y Δ π m a t
  refine exOld H ?_
  intro Z Θ ρ n r w
  refine ((R5WCrossStep.origin R M.names M.ad).source_def (a:=a ∘ ρ) (r:=r) (n.term t) w).and
    (Def.and (Def.or (eq_mark (x:=a ∘ ρ) (y:=fun _ => zero H) (n.term t) (Term.const _)) ?_) ?_)
  · exact (readable M keys).kept_def (π:=fun _ => ()) (by rintro _ rfl;exact Term.const _) _ (n.term t)
  exact R5WCrossStep.child_def R M.names (a:=a ∘ ρ) (r:=r) (x:=π ∘ ρ) (n.term t) w
    ((m.trans n).term (.inl rfl))

variable {M keys}
theorem present (h : (M.slice keys).selected x) : Live M keys x := by
  rcases h with h | ⟨a,k,h⟩
  · obtain ⟨b,r,s,c⟩ := M.hit_mem keys h
    exact ⟨b,r,s,.inl (WithBot.coe_injective ((M.signed keys c).symm.trans (M.inputs.name h))),c⟩
  obtain ⟨b,r,s,c⟩ := M.hit_mem keys h
  obtain rfl : b = a := WithBot.coe_injective ((M.signed keys c).symm.trans (M.inputs.name h))
  exact ⟨b,r,s,.inr k,c⟩

variable (M keys)
theorem liveStock : Stock R H M.u (Live M keys) := by
  refine ⟨M.names,M.ad,live_def M keys,?_⟩
  rintro x ⟨a,r,s,k,ch⟩
  refine ⟨a,r,ch,fun eq => (s.resolve_right fun v => v.1.ne eq.symm).2,fun pos => ?_⟩
  obtain ⟨_,g,t,_,i,h⟩ := s.resolve_left fun v => pos.ne v.1.symm
  obtain ⟨_,_,u,iss,_,moms⟩ := ((M.slice keys).solved _).mp (k.resolve_left pos.ne')
  obtain rfl := issued_unique iss t
  exact ⟨present (moms i r h).1,⟨_,iss,i,h⟩,(moms i r h).2.2⟩

theorem stock : Stock R H M.u (M.slice keys).selected := by
  refine ⟨M.names,M.ad,?_,?_⟩
  · exact (readable M keys).selected_def (π:=fun _ => ())
      (by rintro _ rfl; exact Term.const _) id (.inl rfl)
  intro x h
  obtain ⟨a,r,ch,reg⟩ := M.parent keys h
  refine ⟨a,r,ch,fun z => (reg.resolve_right fun p => p.1.ne z.symm).2,fun t => ?_⟩
  obtain ⟨_,l,ticket,_,b⟩ := reg.resolve_left fun p => t.ne p.1.symm
  exact ⟨l,ticket,b⟩

theorem member (h : Live M keys x) : (M.raw keys).member x := by
  obtain ⟨a,r,s,_,ch⟩ := h
  exact ⟨a,r,s,ch⟩

theorem fresh {g : Old V} (pos : zero H < a) (iss : Issued H a g)
    (dom : Graph.OnDomain (part V) g (NatPlus.wObj H))
    (moms : ∀ x, Mother H g x → (M.slice keys).selected x ∧ (M.slice keys).short a x)
    (h : Mother H g r) (l : Load R H r z f) (st : Step R z w) :
    Live M keys (pack H a r w (put H f (phys R z) a)) := by
  exact ⟨a,r,.inr ⟨pos,g,iss,dom,h⟩,.inr (((M.slice keys).solved _).mpr
    ⟨pos,trivial,_,iss,dom,fun i x p => moms x ⟨i,p⟩⟩),_,_,st,.inr ⟨pos,_,l,rfl⟩⟩

end
end R5HighReadback
