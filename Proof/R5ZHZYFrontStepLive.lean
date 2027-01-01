import R5ZHZYFrontStart
/-! 从 R5WCrossStepLive 移至单点初切。 -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace R5ZHZYFront.Start
open R5WCrossStep
open R5WTerminal
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze
open R5WChanges (Live present phys_def)
noncomputable section
variable {U X Y K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K]
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {x y r t f : Old V} {z w i j : Num V} {a b : O H}

variable (F : Start R names ad keys)

theorem shortest (l : F.live x) {f : Old V} (a : Load R H x z f)
    {J : Old V → Prop} (read : Def V {old} J) (init : J x) :
    ∃ y w h, F.live y ∧ Load R H y w h ∧ J y ∧
      ∀ r v k, F.live r → Load R H r v k → J r → ¬phys R v < phys R w := by
  let Q := fun i => ∃ y w h, F.live y ∧ Load R H y w h ∧ J y ∧ phys R w = i
  have d : Def V {nat} Q := by
    have t : Term {nat} (nat (V := V)) := .inl rfl
    refine exOld H ?_
    intro Z Δ π m y b
    refine exN H ?_
    intro W Θ ρ o w c
    refine exOld H ?_
    intro A Λ σ p h e
    have v := (o.trans p).term b
    have live : Def V Λ (fun r => F.live (y (ρ (σ r)))) := by
      apply F.live_def.comp (y ∘ ρ ∘ σ)
      rintro _ rfl;exact v
    exact live.and ((load_def R names (x := y ∘ ρ ∘ σ) (z := w ∘ σ) v (p.term c) e).and
      (
        ((read.comp (y ∘ ρ ∘ σ) (by rintro _ rfl;exact v)).and
          (phys_def R names (s := w ∘ σ) (t := π ∘ ρ ∘ σ) (p.term c) ((m.trans (o.trans p)).term t)))))
  obtain ⟨_,⟨y,w,h,ly,wy,jy,rfl⟩,min⟩ := leastNum H d ⟨_,x,z,f,l,a,init,rfl⟩
  refine ⟨_,_,_,ly,wy,jy,fun r v k f1 f2 f3 lt => ?_⟩
  rw [← congrFun (congrFun R.less _ ) _] at lt
  exact min _ ((num_lt names _ _).mp lt) ⟨_,_,_,f1,f2,f3,rfl⟩

theorem readLive (l : F.live x) : ∃ b t, F.req b t ∧ R5WCrossStep.Child R H b t x := by
  have v := l.1.1 rfl
  obtain ⟨b,t,_,c⟩ := v
  exact ⟨b,(F.pool_iff b _).mp ⟨l,F.signed _ _ _ c⟩⟩

theorem loaded (l : F.live x) : ∃ z f, Load R H x z f := by
  obtain ⟨_,_,_,c⟩ := F.readLive l
  obtain ⟨_,y,f,_,h,_⟩ := R5WCrossStep.Child.read R c
  exact ⟨_,_,h⟩

theorem ascend {J : Old V → Prop} (low : Def V {old} J)
    (base : ∀ p q, R5WCrossStep.Step R p q → (∃ i, u i = numeral H p) → F.pick (numeral H q) →
      J (numeral H q))
    (next : ∀ b s p q h, zero H < b → F.req b s → Load R H s p h →
      R5WCrossStep.Step R p q → F.pick (pack H b s q (put H h (phys R p) b)) →
      J s → J (pack H b s q (put H h (phys R p) b)))
    (pick : F.pick x) : J x := by
  have d := F.present pick
  obtain ⟨_,_,a⟩ := F.loaded d
  by_contra fail
  have sel := F.pick_def
  obtain ⟨y,w,h,l,load,⟨hit,bad⟩,mn⟩ := F.shortest d a (sel.and low.neg) ⟨pick,fail⟩
  obtain ⟨b,s,reg,p,q,st,c⟩ := F.readLive l
  rcases c with ⟨rfl,rfl,rfl⟩|⟨pos,t,sl,rfl⟩
  · exact bad (base p q st (reg.1.resolve_right fun u => lt_irrefl _ u.1).2 hit)
  apply bad (next b s p q t pos reg sl st hit ?_)
  have old := (F.chosen pos reg).1
  have e := (Load.unique R (R5WCrossStep.push_load R sl st) load).1
  by_contra n
  exact mn s p t (F.present old) sl ⟨old,n⟩ (e ▸ Below.lt R st.1)

theorem exactSlot (i j : Num V) (pick : F.pick x) :
    let A := fun x => Inherit R H x (numeral H i) (numeral H j)
    ((∃ y, A x y) → Has R H x i) ∧ (Has R H x i → ∃! y, A x y) := by
  intro A
  have has : Def V {old} (fun x => Has R H x i) := by
    refine exOrd ?_
    intro Y Δ π k b h
    exact slot_def R names (x := π) (i := fun _ => i) (k.term (.inl rfl)) (Term.const _) h
  obtain ⟨e,t⟩ := quant R names i j
  refine F.ascend ((e.imp has).and (has.imp t)) ?_ ?_ pick
  · intro p q st _ _
    have l := R5WCrossStep.zero_load (H := H) R st
    simp only [Has,Load.slot R l,one_entry,inherit_num R l]
    constructor
    · rintro ⟨_,v,_⟩;exact ⟨_,reply_unique R v st.2,rfl⟩
    rintro ⟨_,rfl,_⟩
    exact ⟨_,⟨st.2,rfl⟩,fun _ h => h.2⟩
  intro b s p q h _ _ l st _ ih
  have new := R5WCrossStep.push_load (H := H) (a := b) R l st
  simp only [Has,R5WCrossStep.inherit_slots R l st,inherit_pack R new]
  constructor
  · rintro ⟨y,⟨v,_⟩|c⟩
    · exact ⟨_,.inr ⟨reply_unique R v st.2,rfl⟩⟩
    obtain ⟨d,w⟩ := ih.1 ⟨y,c⟩
    exact ⟨d,.inl w⟩
  rintro ⟨d,e|⟨rfl,rfl⟩⟩
  · have lt := (l.1 _ _ ((Load.slot R l).mp e)).1
    obtain ⟨y,r,k⟩ := ih.2 ⟨_,e⟩
    exact ⟨_,.inr r,fun z c => k z (c.resolve_left fun t => lt.ne (reply_unique R t.1 st.2))⟩
  refine ⟨_,.inl ⟨st.2,rfl⟩,fun y c => ?_⟩
  rcases c with a|v
  · exact a.2
  obtain ⟨d,e⟩ := ih.1 ⟨_,v⟩
  exact (lt_irrefl _ (l.1 _ _ ((Load.slot R l).mp e)).1).elim

theorem along {J : Old V → Prop} (low : Def V {old} J)
    (base : F.pick t → J t)
    (next : ∀ b s p q h, F.pick s → Load R H s p h → R5WCrossStep.Step R p q → J s → J (pack H b s q (put H h (phys R p) b)))
    (pick : F.pick x) (path : Chain H x t) : J x := by
  have ch : Def V {old} (fun x => Chain H x t) :=
    (chain_form H (Γ := {id}) (x := id) (y := fun _ => t) (.inl rfl) (Term.const _)).low H
      (by rintro _ rfl; exact .inl rfl)
  refine F.ascend (ch.imp low) ?_ ?_ pick path
  · intro p q _ _ h k
    obtain rfl := chain_num.mp k; exact base h
  intro b s p q h pos reg l st h' ih k
  rcases chain_pack.mp k with rfl|c
  · exact base h'
  exact next _ _ _ _ _ (F.chosen pos reg).1 l st (ih c)

theorem prefix_picked (pick : F.pick x) (path : Chain H x t) :
    F.pick t := by
  by_contra n
  have l : Def V {old} (fun _ : Old V => False) := by
    have v : Term {old} (old (V := V)) := .inl rfl
    exact (Def.eq v v).neg.congr fun _ => iff_false_intro (not_not.mpr rfl)
  exact F.along l (fun h => n h) (fun _ _ _ _ _ _ _ _ h => h) pick path

theorem prefix_slot (pick : F.pick x) (path : Chain H x t)
    (h : R5WFreeze.Slot R H t i b) : R5WFreeze.Slot R H x i b := by
  have l := slot_def R names (Γ := {old}) (x := id) (i := fun _ => i) (a := fun _ => b)
    (.inl rfl) (Term.const _) (Term.const _)
  exact F.along l (fun _ => h)
    (fun _ _ _ _ _ _ p st w => (R5WCrossStep.inherit_slots R p st).mpr (.inl w)) pick path
end
end R5ZHZYFront.Start
