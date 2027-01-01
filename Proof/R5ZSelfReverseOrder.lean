import R5ZSelfReverseScreen
/-! 算术序的实际序型。每个输出可有多条验史，平局按自然数比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZSelfReverse
open R5ZHZYCover R4Validity OneY.PairPTO.ACA R5WCode Ordinal
open R5WReselectReview (Cut below)
open R5PointAnchor (code)
open R5TriProbe (R position)
open R5ZFullPairRank.Height (relation)
open scoped R5WCode
noncomputable section
attribute [local instance] R5WEqualityWindow.orderF
variable {n : ℕ}

abbrev Ticket (n : ℕ) := {i // OmegaY.PTO.Gap.Descent.inside standard (screen n).order.dom i}

def send (x : Cut) (h : Ext n x) : Ticket n :=
  let y : Earlier 1 0 := ⟨x.val,(R5TriProbe.compare _ _).mp ((interval.mp h).2.trans (inside n))⟩
  ⟨history y,((screen n).std _).mpr ⟨(history_spec y).1,Option.isSome_iff_exists.mpr ⟨_,(history_spec y).2⟩,
    by rw [output];exact (keep_iff n x).mpr h⟩⟩

theorem from_ticket (i : Ticket n) : ∃ x, Ext n x ∧ word 1 (check 1) i.val = code x := by
  obtain ⟨_,v,h⟩ := ((screen n).std _).mp i.property
  obtain ⟨b,g⟩ := Option.isSome_iff_exists.mp v
  obtain ⟨E,s,rfl⟩ := (generated_iff b).mp (generated g)
  rw [R5WCode.physical,word_eq g] at h
  let x : Cut := ⟨⟨E,s⟩,((keep n E).mp h).2.2.trans (gate n).property⟩
  exact ⟨x,(keep_iff n _).mp h,word_eq g⟩

def pick (i : Ticket n) := (from_ticket i).choose

theorem seen (i : Ticket n) : Ext n (pick i) := (from_ticket i).choose_spec.1

theorem text (i : Ticket n) : word 1 (check 1) i.val = code (pick i) := (from_ticket i).choose_spec.2

theorem pick_send (x : Cut) (h : Ext n x) : pick (send x h) = x := by
  apply Subtype.ext;apply Subtype.ext;apply enc_injective
  exact (text (send x h)).symm.trans (word_eq (history_spec _).2)

theorem earlier_iff (i j : Ticket n) : relation (screen n).order i j ↔
    R (pick i) < R (pick j) ∨ pick i = pick j ∧ i.val < j.val := by
  refine (full.spec.rel _ _).trans ?_
  rw [earlier,text,text,code,code,lt_iff,←R5TriProbe.compare]
  exact or_congr Iff.rfl (and_congr ⟨fun h => Subtype.ext (Subtype.ext (enc_injective h)),
    fun h => congrArg code h⟩ Iff.rfl)

theorem place (h : Ext n (slim n)) (x : Cut) (l : R x < R (gate n)) :
    ∃ y, Ext n y ∧ R y = R (slim n) + R x := by
  have p := isPrincipal_add_omega0_opow (R (gate n))
  rw [fixed] at p
  have v := p (interval.mp h).2 l
  have q := v.trans ((position _).trans_lt (typein_lt_type below (gate n)))
  obtain ⟨y,e⟩ := typein_surj below q
  rw [←position] at e
  exact ⟨y,interval.mpr (by rw [e];exact ⟨self_le_add_right _ _,v⟩),e⟩

theorem left (n : ℕ) : R (gate n) ≤ (screen n).order.otp := by
  letI := R5TriProbe.order (gate n)
  letI : IsWellOrder _ (relation (screen n).order) := (screen n).order.wo
  let A := {x // BTBMS.Std.lt x (gate n).val}
  let lift (x : A) : Cut := ⟨x.val,lt_trans x.property (gate n).property⟩
  have f (x : A) := place (interval.mpr ⟨le_rfl,space n⟩) (lift x) ((R5TriProbe.compare _ _).mpr x.property)
  let F (x : A) := send (f x).choose (f x).choose_spec.1
  have v (x : A) : R (pick (F x)) = R (slim n) + R (lift x) := by
    unfold F;rw [pick_send];exact (f x).choose_spec.2
  have inj : Function.Injective F := by
    intro x y e
    have a := v x
    rw [e,v,add_right_inj,position,position,typein_inj] at a
    exact Subtype.ext (congrArg (fun z : Cut => z.val) a.symm)
  refine (type_le_iff' (r:=R5WEqualityWindow.pred (gate n).val) (s:=relation (screen n).order)).mpr
    ⟨⟨⟨F,inj⟩,?_⟩⟩
  intro x y
  change relation (screen n).order (F x) (F y) ↔ (lift x).val.val < (lift y).val.val
  rw [earlier_iff,v,v,←R5TriProbe.compare,add_lt_add_iff_left]
  apply or_iff_left_of_imp
  rintro ⟨eq,l⟩
  have a := v x
  rw [eq,v,add_right_inj,position,position,typein_inj] at a
  have e : y = x := Subtype.ext (congrArg (fun z : Cut => z.val) a)
  subst y;exact (lt_irrefl _ l).elim
end
end R5ZSelfReverse
