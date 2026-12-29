import R5HighEventsRows

/-! 最小坏名从全部预选纤维求出。实选交和冻结重读的有界式不查当前位。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5HighEvents.Plan.Matches
open OmegaY.PTO.Gap Thin Reduct HeadClock BoundedDef HullTriangle Function
open HeadClock.OldDef (Base Obj)
open R5HighAux.Old R5HighCuts R5WDescent R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {G : Grid K n B} {Key Size : Type}
  {p : Plan K n} {A : History G} {z : Obj B} (m : p.Matches A z)
  {S : Obj B → Oracle K (n+6) B} (st : Stored B S) (eq : A.table = S z)
  (D : G.Detectable)
include m st eq

theorem pick_def : Def B.V (up {D.events.code} old) (fun y => A.pick y.1 y.2) := by
  have u : Term {D.events.code} D.events.code := .inl rfl
  refine Def.congr (P:=fun y : G.E × Obj B => A.table (ofLex y.1.val).1 (ofLex y.1.val).2
    (R5HighBody.chosen B y.2)) ?_ (fun y => m.selected y.2 y.1)
  rw [eq]
  refine D.via (e:=Prod.fst) (u.fst old) (fun y s => S z (ofLex s).1 (ofLex s).2
    (R5HighBody.chosen B y.2)) ?_
  intro Y Δ π r i t l
  exact R5HighBody.chosen_bound st i (t:=t) (z:=fun _ => z) (x:=Prod.snd ∘ π) l
    (Term.const _) (r.term (Term.snd _ _))

variable [Zero (Num B.V)] (W : Physical G Key Size)

theorem member (init : Def B.V {old} W.init) :
    Def B.V (up {D.events.code} old) (fun y => (W.fibres A y.1).member y.2) := by
  let C := D.events
  let Γ := up {C.code} (old (V:=B.V))
  have u : Term {C.code} C.code := .inl rfl
  have prior : Def B.V (up Γ C.code) (fun y => y.2 < y.1.1) :=
    (C.le (g:=fun y : (G.E × Obj B) × G.E => y.1.1) (h:=Prod.snd) ((u.fst old).fst _) (Term.snd _ _)).neg.congr
      fun _ => not_le
  have sel : Def B.V (up Γ C.code) (fun y => A.pick y.2 y.1.2) := by
    apply (m.pick_def st eq D).comp (fun y : (G.E × Obj B) × G.E => (y.2,y.1.2))
    rintro _ (rfl|⟨⟨t,h⟩,rfl⟩)
    · exact (Term.snd _ _).fst _
    obtain rfl : t = D.events.code := h
    exact Term.snd _ _
  have pool := (prior.imp sel).all C.cover
  have low : Def B.V Γ (fun y => (ofLex y.1.val).1.val = 0) := by
    refine D.via (e:=Prod.fst) (u.fst old) (fun _ s => (ofLex s).1.val = 0) ?_
    exact fun _ _ i _ _ => Def.constProp B.H.height (i.val = 0)
  have first : Def B.V Γ (fun y => W.init y.2) := by
    apply init.comp Prod.snd
    rintro _ (rfl : _ = old); exact Term.snd _ _
  refine ((low.and first).or (low.neg.and pool)).congr ?_
  intro y
  change _ ↔ W.input A y.1 y.2
  unfold Physical.input
  split <;> rename_i l <;> simp only [l,not_true_eq_false,not_false_eq_true,true_and,false_and,or_false,false_or]; rfl

variable [LinearOrder Key] (k : R5WFreeze.Keys B.V Key)

theorem data (names : BareRun.Named B.H) (init : Def B.V {old} W.init)
    (cut : Calc B.H (up {D.events.code} old) (fun y => W.L.point y.1 y.2))
    (key_eq : W.key = k.value) : TableData D.events (W.fibres A) := by
  letI := numOrder B.H
  let C := D.events
  have t : Term {C.code} C.code := .inl rfl
  refine ⟨m.member st eq D W init,?_,?_⟩
  · refine (cut.fst mark).bind (numbers B.H) (S:=fun z => R5WChoose.tag
      (R5WFreeze.label W.R B.H z.1.1.2 z.2) = z.1.2) ?_
    exact R5WFreeze.label_def W.R names (u:=fun z : ((G.E × Obj B) × O B.H) × Num B.V => z.1.1.2) (t:=Prod.snd) (d:=fun z : ((G.E × Obj B) × O B.H) × Num B.V => z.1.2)
      (((Term.snd _ _).fst _).fst _) (Term.snd _ _) ((Term.snd _ _).fst _)
  let Δ := up (up {C.code} (old (V:=B.V))) (old (V:=B.V))
  have r : Calc B.H Δ (fun z => W.L.point z.1.1 z.2) := by
    apply cut.comp (fun z : (G.E × Obj B) × Obj B => (z.1.1,z.2))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact Term.snd _ _
    obtain rfl : j = D.events.code := hj
    exact (t.fst _).fst _
  unfold Physical.fibres
  simp only [key_eq]
  refine (cut.fst old).bind (numbers B.H) (S:=fun z => k.value z.1.1.2 z.2 <
    k.value z.1.2 (W.L.point z.1.1.1 z.1.2)) ?_
  refine (r.fst nat).bind (numbers B.H) (S:=fun z => k.value z.1.1.1.2 z.1.2 <
    k.value z.1.1.2 z.2) ?_
  apply k.less.comp (fun z : (((G.E × Obj B) × Obj B) × Num B.V) × Num B.V =>
    (((z.1.1.1.2,z.1.2),z.1.1.2),z.2))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨_,rfl|⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩⟩,rfl⟩)
  · exact Term.snd _ _
  · exact ((Term.snd _ _).fst _).fst _
  · exact (Term.snd _ _).fst _
  obtain rfl : j = old := hj
  exact (((Term.snd _ _).fst _).fst _).fst _

theorem names (I : Inputs B.H) (names : BareRun.Named B.H) (init : Def B.V {old} W.init)
    (cut : Calc B.H (up {D.events.code} old) (fun y => W.L.point y.1 y.2))
    (key_eq : W.key = k.value) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) I.h
    (W.fibres A G.first).leastBad I.D ↑(zero B.H) →
    ∃ β, Nonempty (FirstNames B.H D.events β) ∧ Sheet D.events (W.fibres A) β ∧
      β G.first = ↑(zero B.H) ∧
      ∀ e, (∃ a v, (W.fibres A e).candidate I.D a v) → (W.fibres A e).leastBad I.D (β e) := by
  letI := numOrder B.H
  letI := numBot (H:=B.H) I.h
  intro base
  obtain ⟨β,f,s,_,least⟩ := (m.data st eq D W k names init cut key_eq).first I.h I.D I.adm
  refine ⟨β,f,s,?_,least⟩
  obtain ⟨x,v,h,l⟩ := base.1
  have low := least G.first ⟨_,v,h⟩
  obtain ⟨y,t⟩ := low.1
  exact le_antisymm (low.2 _ x ⟨v,h,l⟩) (base.2 _ y t)

end
end R5HighEvents.Plan.Matches
