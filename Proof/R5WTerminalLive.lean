import R5WTerminalRows
import R5WChangesBook
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WTerminal
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze
open R5WChanges (Live present shortest same_step earlier_head)
noncomputable section
variable {U X Y K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r t f : Old V} {z w i j : Num V} {a b : O H}

variable (m : Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
include m first

theorem readLive (l : Live F g x) : ∃ b t, (origin R names ad).request F g b t ∧ Child R H b t x := by
  have v := ((F.bottom_mem _ x).mp l).1
  rw [m.table] at v
  obtain ⟨b,t,_,c⟩ := v
  exact ⟨b,(pool_iff m first g b _).mp ⟨l,signed m first _ _ _ c⟩⟩

theorem loaded (l : Live F g x) : ∃ z f, Load R H x z f := by
  obtain ⟨_,_,_,c⟩ := readLive m first l
  obtain ⟨_,y,f,_,h,_⟩ := Child.read R c
  exact ⟨_,_,h⟩

include run

theorem ascend {J : Old V → Prop} (low : Def V {old} J)
    (base : ∀ p q, Step R p q → (∃ i, u i = numeral H p) → F.picked (view V g) F.first (numeral H q) →
      J (numeral H q))
    (next : ∀ b s p q h, zero H < b → (origin R names ad).request F g b s → Load R H s p h →
      Step R p q → F.picked (view V g) F.first (pack H b s q (put H h (phys R p) b)) →
      J s → J (pack H b s q (put H h (phys R p) b)))
    (pick : F.picked (view V g) F.first x) : J x := by
  have d := R5WChanges.present run pick
  obtain ⟨_,_,a⟩ := loaded m first d
  by_contra fail
  have sel : Def V {old} (F.picked (view V g) F.first) :=
    F.picked_def (known_view (Term.const g)) (e := fun _ => F.first) (x := id) (Term.const _) (.inl rfl)
  obtain ⟨y,w,h,l,load,eq,⟨hit,bad⟩,mn⟩ := shortest R d a (sel.and low.neg) ⟨pick,fail⟩
  obtain ⟨b,s,reg,p,q,st,c⟩ := readLive m first l
  rcases c with ⟨rfl,rfl,rfl⟩|⟨pos,t,sl,rfl⟩
  · exact bad (base p q st (reg.1.resolve_right fun u => lt_irrefl _ u.1).2 hit)
  apply bad (next b s p q t pos reg sl st hit ?_)
  have old := ((origin R names ad).chosen F run pos reg).1
  have e := (Load.unique R (push_load R sl st) load).1
  by_contra n
  exact mn s p t (R5WChanges.present run old) sl (earlier_head st (e.symm ▸ eq)) ⟨old,n⟩ (e ▸ Step.lt R st)

omit m first run in
theorem quant (R : RawModel (Tests V)) (names : BareRun.Named H) (i j : Num V) :
    let A := fun x => Inherit R H x (numeral H i) (numeral H j)
    Def V {old} (fun x => ∃ y, A x y) ∧ Def V {old} (fun x => ∃! y, A x y) := by
  intro A
  have gen : Form V {id} (fun x => ∃ y, A x y) := by
    refine Form.ex H ?_
    intro Y Δ π k y h
    exact inherit_form R names (k.term (.inl rfl)) (Term.const _) (Term.const _) h
  have one : Form V {id} (fun x => ∃! y, A x y) := by
    unfold ExistsUnique
    refine Form.ex H ?_
    intro Y Δ π k y h
    have b := k.term (show Term {id} (id : Old V → Old V) from .inl rfl)
    refine (inherit_form R names b (Term.const _) (Term.const _) h).and (Form.all H ?_)
    intro Z Θ ρ l z t
    exact (inherit_form R names (l.term b) (Term.const _) (Term.const _) t).imp (Form.eq t (l.term h))
  exact ⟨gen.low H (by rintro _ rfl; exact .inl rfl),one.low H (by rintro _ rfl; exact .inl rfl)⟩

def Has (R : RawModel (Tests V)) (H : HeadData V) (x : Old V) (i : Num V) :=
  ∃ b, R5WFreeze.Slot R H x i b

theorem exactSlot (i j : Num V) (pick : F.picked (view V g) F.first x) :
    let A := fun x => Inherit R H x (numeral H i) (numeral H j)
    ((∃ y, A x y) → Has R H x i) ∧ (Has R H x i → ∃! y, A x y) := by
  intro A
  have has : Def V {old} (fun x => Has R H x i) := by
    refine exOrd ?_
    intro Y Δ π k b h
    exact slot_def R names (x := π) (i := fun _ => i) (k.term (.inl rfl)) (Term.const _) h
  obtain ⟨e,t⟩ := quant R names i j
  refine ascend m first run ((e.imp has).and (has.imp t)) ?_ ?_ pick
  · intro p q st _ _
    have l := zero_load (H := H) R st
    simp only [Has,Load.slot R l,one_entry,inherit_num R l]
    constructor
    · rintro ⟨_,v,_⟩;exact ⟨_,reply_unique R v st.2.2.2.2,rfl⟩
    rintro ⟨_,rfl,_⟩
    exact ⟨_,⟨st.2.2.2.2,rfl⟩,fun _ h => h.2⟩
  intro b s p q h _ _ l st _ ih
  have new := push_load (H := H) (a := b) R l st
  simp only [Has,inherit_slots R l st,inherit_pack R new]
  constructor
  · rintro ⟨y,⟨v,_⟩|c⟩
    · exact ⟨_,.inr ⟨reply_unique R v st.2.2.2.2,rfl⟩⟩
    obtain ⟨d,w⟩ := ih.1 ⟨y,c⟩
    exact ⟨d,.inl w⟩
  rintro ⟨d,e|⟨rfl,rfl⟩⟩
  · have lt := (l.1 _ _ ((Load.slot R l).mp e)).1
    obtain ⟨y,r,k⟩ := ih.2 ⟨_,e⟩
    exact ⟨_,.inr r,fun z c => k z (c.resolve_left fun t => lt.ne (reply_unique R t.1 st.2.2.2.2))⟩
  refine ⟨_,.inl ⟨st.2.2.2.2,rfl⟩,fun y c => ?_⟩
  rcases c with a|v
  · exact a.2
  obtain ⟨d,e⟩ := ih.1 ⟨_,v⟩
  exact (lt_irrefl _ (l.1 _ _ ((Load.slot R l).mp e)).1).elim

theorem along {J : Old V → Prop} (low : Def V {old} J)
    (base : F.picked (view V g) F.first t → J t)
    (next : ∀ b s p q h, F.picked (view V g) F.first s → Load R H s p h → Step R p q → J s → J (pack H b s q (put H h (phys R p) b)))
    (pick : F.picked (view V g) F.first x) (path : Chain H x t) : J x := by
  have ch : Def V {old} (fun x => Chain H x t) :=
    (chain_form H (Γ := {id}) (x := id) (y := fun _ => t) (.inl rfl) (Term.const _)).low H
      (by rintro _ rfl; exact .inl rfl)
  refine ascend m first run (ch.imp low) ?_ ?_ pick path
  · intro p q _ _ h k
    obtain rfl := chain_num.mp k; exact base h
  intro b s p q h pos reg l st h' ih k
  rcases chain_pack.mp k with rfl|c
  · exact base h'
  exact next _ _ _ _ _ ((origin R names ad).chosen F run pos reg).1 l st (ih c)

theorem prefix_picked (pick : F.picked (view V g) F.first x) (path : Chain H x t) :
    F.picked (view V g) F.first t := by
  by_contra n
  have l : Def V {old} (fun _ : Old V => False) := by
    have v : Term {old} (old (V := V)) := .inl rfl
    exact (Def.eq v v).neg.congr fun _ => iff_false_intro (not_not.mpr rfl)
  exact along m first run l (fun h => n h) (fun _ _ _ _ _ _ _ _ h => h) pick path

theorem prefix_slot (pick : F.picked (view V g) F.first x) (path : Chain H x t)
    (h : R5WFreeze.Slot R H t i b) : R5WFreeze.Slot R H x i b := by
  have l := slot_def R names (Γ := {old}) (x := id) (i := fun _ => i) (a := fun _ => b)
    (.inl rfl) (Term.const _) (Term.const _)
  exact along m first run l (fun _ => h)
    (fun _ _ _ _ _ _ p st w => (inherit_slots R p st).mpr (.inl w)) pick path
end
end R5WTerminal
