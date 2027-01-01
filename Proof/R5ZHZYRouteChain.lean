import R5ZHZYRouteLink
/-! 从首切可定义的取用谓词回溯旧票，恢复继承槽及复制记录。 -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WFreeze R5WBranches R5ZHZYCover R5ZHZYScan.Times
noncomputable section
variable {U I : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {m b : ℕ} {d : Num V → Num V} {u : Num V → Old V}
  [LinearOrder I] {key : Old V → I} {r : Ranking H}
namespace Input
open R5WHistory (Answer Parent Listed reply Attached Reaches)
open R5WChanges (Copy used query OnRoute)
open R5WCrossStep (Below depth)
open R5WReselectSend (Record Bill)
open R5WRender (entire originAt)
variable (X : Input H R d u m b) {W : X.E → Row H} (run : X.Done W)
  {x y f h : Old V} {z w s t v i j k r₀ : Num V}
open R5WCrossStep (Child Step Valid below_pr zero_load push_load inherit_slots)
open R5WTerminal (Has Chain Inherit lenAt kid Output markHigh)
variable {a a₀ : O H} {q t₀ : Old V}
open R5WTerminal (quant inherit_num inherit_pack chain_pack chain_num chain_form CopyAt place test_num copy_num copy_pack)
variable {t : Old V}
include run
theorem exactSlot (i j : Num V) (pick : (W X.startCut).take x) :
    let A := fun x => Inherit R H x (numeral H i) (numeral H j)
    ((∃ y, A x y) → Has R H x i) ∧ (Has R H x i → ∃! y, A x y) := by
  intro A
  have has : Def V {old} (fun x => Has R H x i) := by
    refine exOrd ?_
    intro Y Δ π k b h
    exact slot_def R X.names (x := π) (i := fun _ => i) (k.term (.inl rfl)) (Term.const _) h
  obtain ⟨e,t⟩ := quant R X.names i j
  refine ascend X run ((e.imp has).and (has.imp t)) ?_ ?_ pick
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
    (base : (W X.startCut).take t → J t)
    (next : ∀ b s p q h, (W X.startCut).take s → Load R H s p h → R5WCrossStep.Step R p q → J s → J (pack H b s q (put H h (phys R p) b)))
    (pick : (W X.startCut).take x) (path : Chain H x t) : J x := by
  have ch : Def V {old} (fun x => Chain H x t) :=
    (chain_form H (Γ := {id}) (x := id) (y := fun _ => t) (.inl rfl) (Term.const _)).low H
      (by rintro _ rfl; exact .inl rfl)
  refine ascend X run (ch.imp low) ?_ ?_ pick path
  · intro p q _ _ h k
    obtain rfl := chain_num.mp k; exact base h
  intro b s p q h pos reg l st h' ih k
  rcases chain_pack.mp k with rfl|c
  · exact base h'
  exact next _ _ _ _ _ (X.chosen run pos reg).1 l st (ih c)

theorem prefix_picked (pick : (W X.startCut).take x) (path : Chain H x t) :
    (W X.startCut).take t := by
  by_contra n
  have l : Def V {old} (fun _ : Old V => False) := by
    have v : Term {old} (old (V := V)) := .inl rfl
    exact (Def.eq v v).neg.congr fun _ => iff_false_intro (not_not.mpr rfl)
  exact along X run l (fun h => n h) (fun _ _ _ _ _ _ _ _ h => h) pick path

theorem prefix_slot {b : O H} (pick : (W X.startCut).take x) (path : Chain H x t)
    (h : R5WFreeze.Slot R H t i b) : R5WFreeze.Slot R H x i b := by
  have l := slot_def R X.names (Γ := {old}) (x := id) (i := fun _ => i) (a := fun _ => b)
    (.inl rfl) (Term.const _) (Term.const _)
  exact along X run l (fun _ => h)
    (fun _ _ _ _ _ _ p st w => (inherit_slots R p st).mpr (.inl w)) pick path
theorem prefix_below (pick : (W X.startCut).take x) (path : Chain H x t) {h : Old V}
    (p : Load R H t w h) (l : Load R H x z f) : w = z ∨ Below R w z := by
  let J := fun y => w = R5WFreeze.address R H y ∨ Below R w (R5WFreeze.address R H y)
  have d : Def V {old} J := by
    refine (address_read R X.names).bind (numbers H) (S := fun y => w = y.2 ∨ Below R w y.2) ?_
    have e := R5WFreeze.test_def R X.names ((Raw.PR.id.left.eq Raw.PR.id.right).or below_pr)
      (z := fun _ => w) (y := Prod.snd) (Γ := up {old (V := V)} nat) (Term.const _) (Term.snd _ _)
    simpa only [R.left_pair,R.right_pair] using e
  rw [← address_eq R l]
  refine along X run d (fun _ => .inl (address_eq R p).symm) ?_ pick path
  intro b s v q a sel load st e
  unfold J at e ⊢
  rw [address_eq R load] at e
  rw [address_eq R (push_load R load st)]
  exact .inr (e.elim (fun h => h.symm ▸ st.1) (fun h => Below.trans R h st.1))

/-- 原母原名的两次签发，第二次只替换末址，同一已选记录及其原日志可查。 -/
theorem open_source (pick : (W X.startCut).take x) (l : Load R H x z f)
    (down : Below R z w) (e : Reply R (head R w) i)
    (inh : Inherit R H x (numeral H i) (numeral H w) y) :
    (X.T W X.startCut).member y ∧ ∃ b t r p q h, Slot R H x i b ∧ Chain H x t ∧ (W X.startCut).take t ∧
      X.request W b r ∧ phys R p = i ∧ R5WCrossStep.Step R p q ∧ R5WCrossStep.Step R p w ∧ Below R q w ∧
      R5WCrossStep.Child R H b r t ∧ R5WCrossStep.Child R H b r y ∧ Load R H t q h ∧ Load R H y w h ∧
      CopyAt H t (numeral H w) y ∧ (X.T W X.startCut).name t = ↑b ∧ (X.T W X.startCut).name y = ↑b := by
  obtain ⟨t,path,r,place',reply,copy⟩ := inh
  have sel := prefix_picked X run pick path
  obtain ⟨b,s,req,p,q,st,c⟩ := X.readLive (Plan.present run.run sel)
  have ct : R5WCrossStep.Child R H b s t := ⟨p,q,st,c⟩
  have load : ∃ h, Load R H t q h ∧ Entry H h (phys R p) b := by
    rcases c with ⟨rfl,_,rfl⟩|⟨_,_,a,rfl⟩
    · exact ⟨_,zero_load R st,one_entry.mpr ⟨rfl,rfl⟩⟩
    exact ⟨_,push_load R a st,put_entry.mpr (.inr ⟨rfl,rfl⟩)⟩
  obtain ⟨h,ld,hit⟩ := load
  obtain rfl := (place ld).mp place'
  obtain rfl : i = phys R p := reply_unique R ((test_num (P := fun a k => Reply R (head R a) k)).mp reply) st.2
  have qw : Below R q w := (prefix_below X run pick path ld l).elim
    (fun h => h.symm ▸ down) (fun h => Below.trans R h down)
  have st' : R5WCrossStep.Step R p w := ⟨Below.trans R st.1 qw,e⟩
  have cy : R5WCrossStep.Child R H b s y ∧ Load R H y w h := by
    rcases c with ⟨rfl,rfl,rfl⟩|⟨pos,d,a,rfl⟩
    · obtain rfl := copy_num.mp copy
      obtain rfl := (Load.unique R ld (zero_load R st)).2
      exact ⟨⟨_,_,st',.inl ⟨rfl,rfl,rfl⟩⟩,zero_load R st'⟩
    obtain rfl := copy_pack.mp copy
    obtain rfl := (Load.unique R ld (push_load R a st)).2
    exact ⟨⟨_,_,st',.inr ⟨pos,_,a,rfl⟩⟩,push_load R a st'⟩
  have live := X.child W cy.1 req.1 req.2
  exact ⟨live.1,b,t,s,p,q,h,prefix_slot X run pick path ⟨_,_,ld,hit⟩,path,sel,req,rfl,
    st,st',qw,ct,cy.1,ld,cy.2,copy,(X.child W ct req.1 req.2).2,live.2⟩
end Input
end
end R5ZHZYScan
