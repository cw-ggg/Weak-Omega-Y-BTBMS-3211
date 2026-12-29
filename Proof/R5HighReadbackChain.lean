import R5HighReadbackStock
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


open R5WTerminal
open R5WCrossStep (Child Step push_load zero_load inherit_slots below_pr)
theorem exactSlot (i j : Num V) (pick : (M.slice keys).selected x) :
    let A := fun x => Inherit R H x (numeral H i) (numeral H j)
    ((∃ y, A x y) → Has R H x i) ∧ (Has R H x i → ∃! y, A x y) := by
  intro A
  have has : Def V {old} (fun x => Has R H x i) := by
    refine exOrd ?_
    intro Y Δ π k b h
    exact slot_def R M.names (x := π) (i := fun _ => i) (k.term (.inl rfl)) (Term.const _) h
  obtain ⟨e,t⟩ := quant R M.names i j
  refine (stock M keys).ascend ((e.imp has).and (has.imp t)) ?_ ?_ pick
  · intro p q st _ _
    have l := zero_load (H := H) R st
    simp only [Has,Load.slot R l,one_entry,inherit_num R l]
    constructor
    · rintro ⟨_,v,_⟩;exact ⟨_,reply_unique R v st.2,rfl⟩
    rintro ⟨_,rfl,_⟩
    exact ⟨_,⟨st.2,rfl⟩,fun _ h => h.2⟩
  intro b s p q h _ _ l st _ ih
  have new := push_load (H := H) (a := b) R l st
  simp only [Has,inherit_slots R l st,inherit_pack R new]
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
    (base : (M.slice keys).selected t → J t)
    (next : ∀ b s p q h, Load R H s p h → Step R p q → J s → J (pack H b s q (put H h (phys R p) b)))
    (pick : (M.slice keys).selected x) (path : Chain H x t) : J x := by
  have ch : Def V {old} (fun x => Chain H x t) :=
    (chain_form H (Γ := {id}) (x := id) (y := fun _ => t) (.inl rfl) (Term.const _)).low H
      (by rintro _ rfl; exact .inl rfl)
  refine (stock M keys).ascend (ch.imp low) ?_ ?_ pick path
  · intro p q _ _ h k
    obtain rfl := chain_num.mp k; exact base h
  intro b s p q h pos _ l st h' ih k
  rcases chain_pack.mp k with rfl|c
  · exact base h'
  exact next _ _ _ _ _ l st (ih c)

theorem prefix_picked (pick : (M.slice keys).selected x) (path : Chain H x t) :
    (M.slice keys).selected t := by
  by_contra n
  have l : Def V {old} (fun _ : Old V => False) := by
    have v : Term {old} (old (V := V)) := .inl rfl
    exact (Def.eq v v).neg.congr fun _ => iff_false_intro (not_not.mpr rfl)
  exact along M keys l (fun h => n h) (fun _ _ _ _ _ _ _ h => h) pick path

theorem prefix_slot (pick : (M.slice keys).selected x) (path : Chain H x t)
    (h : R5WFreeze.Slot R H t i b) : R5WFreeze.Slot R H x i b := by
  have l := slot_def R M.names (Γ := {old}) (x := id) (i := fun _ => i) (a := fun _ => b)
    (.inl rfl) (Term.const _) (Term.const _)
  exact along M keys l (fun _ => h)
    (fun _ _ _ _ _ p st w => (inherit_slots R p st).mpr (.inl w)) pick path
theorem prefix_below (pick : (M.slice keys).selected x) (path : Chain H x t) {h : Old V}
    (p : Load R H t w h) (l : Load R H x z f) : w = z ∨ Below R w z := by
  let J := fun y => w = R5WFreeze.address R H y ∨ Below R w (R5WFreeze.address R H y)
  have d : Def V {old} J := by
    refine (address_read R M.names).bind (numbers H) (S := fun y => w = y.2 ∨ Below R w y.2) ?_
    have e := R5WFreeze.test_def R M.names ((Raw.PR.id.left.eq Raw.PR.id.right).or below_pr)
      (z := fun _ => w) (y := Prod.snd) (Γ := up {old (V := V)} nat) (Term.const _) (Term.snd _ _)
    simpa only [R.left_pair,R.right_pair] using e
  rw [← address_eq R l]
  refine along M keys d (fun _ => .inl (address_eq R p).symm) ?_ pick path
  intro b s v q a load st e
  unfold J at e ⊢
  rw [address_eq R load] at e
  rw [address_eq R (push_load R load st)]
  exact .inr (e.elim (fun h => h.symm ▸ st.1) (fun h => Below.trans R h st.1))

/-- 原母原名的两次签发，第二次只替换末址，同一已选记录及其原日志可查。 -/
theorem open_source (pick : (M.slice keys).selected x) (l : Load R H x z f)
    (down : Below R z w) (e : Reply R (head R w) i)
    (inh : Inherit R H x (numeral H i) (numeral H w) y) :
    Live M keys y ∧ ∃ b t r p q h, Slot R H x i b ∧ Chain H x t ∧ (M.slice keys).selected t ∧
      (R5WCrossStep.origin R M.names M.ad).source b r ∧ phys R p = i ∧ Step R p q ∧ Step R p w ∧ Below R q w ∧
      Child R H b r t ∧ Child R H b r y ∧ Load R H t q h ∧ Load R H y w h ∧
      CopyAt H t (numeral H w) y ∧ (M.raw keys).name t = ↑b ∧ (M.raw keys).name y = ↑b := by
  obtain ⟨t,path,r,place',reply,copy⟩ := inh
  have sel := prefix_picked M keys pick path
  obtain ⟨b,s,req,keep,p,q,st,c⟩ := (present sel)
  have ct : Child R H b s t := ⟨p,q,st,c⟩
  have load : ∃ h, Load R H t q h ∧ Entry H h (phys R p) b := by
    rcases c with ⟨rfl,_,rfl⟩|⟨_,_,a,rfl⟩
    · exact ⟨_,zero_load R st,one_entry.mpr ⟨rfl,rfl⟩⟩
    exact ⟨_,push_load R a st,put_entry.mpr (.inr ⟨rfl,rfl⟩)⟩
  obtain ⟨h,ld,hit⟩ := load
  obtain rfl := (place ld).mp place'
  obtain rfl : i = phys R p := reply_unique R ((test_num (P := fun a k => Reply R (head R a) k)).mp reply) st.2
  have qw : Below R q w := (prefix_below M keys pick path ld l).elim
    (fun h => h.symm ▸ down) (fun h => Below.trans R h down)
  have st' : Step R p w := ⟨Below.trans R st.1 qw,e⟩
  have cy : Child R H b s y ∧ Load R H y w h := by
    rcases c with ⟨rfl,rfl,rfl⟩|⟨pos,d,a,rfl⟩
    · obtain rfl := copy_num.mp copy
      obtain rfl := (Load.unique R ld (zero_load R st)).2
      exact ⟨⟨_,_,st',.inl ⟨rfl,rfl,rfl⟩⟩,zero_load R st'⟩
    obtain rfl := copy_pack.mp copy
    obtain rfl := (Load.unique R ld (push_load R a st)).2
    exact ⟨⟨_,_,st',.inr ⟨pos,_,a,rfl⟩⟩,push_load R a st'⟩
  have live : Live M keys y := ⟨_,_,req,keep,cy.1⟩
  exact ⟨live,b,t,s,p,q,h,prefix_slot M keys pick path ⟨_,_,ld,hit⟩,path,sel,req,rfl,
    st,st',qw,ct,cy.1,ld,cy.2,copy,M.signed keys ct,M.signed keys cy.1⟩

end
end R5HighReadback
