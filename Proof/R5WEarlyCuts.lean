import R5WEarlyFlag

/-! 在连续的纯空右切间定位唯一左切，给两个相邻步统一的游标读法。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WEarly
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WArrivals R5WModelReview
open R5WChart
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)} {n : ℕ} {M : Thin.Model true (n+1) V}
  {A : Raw (Tests V)} (F : Source H n X)

theorem bridge (h : letI := numOrder H; KeyDecode.Numbers A) (i : Num V) :
    ∃ e, Adjacent (bareDue F i) e ∧ Adjacent e (bareDue F (A.S i)) := by
  letI := numOrder H
  have succ (k j : Num V) : k < bump H j ↔ k ≤ j := by
    rw [← (cast_strict H).lt_iff_lt,bump_cast,lt_next_iff]
    exact (cast_strict H).le_iff_le
  have eq : bump H i = A.S i := le_antisymm
    (le_of_not_gt fun l => ((h.lt_succ _ _).mpr ((succ _ _).mp l)).false)
    (le_of_not_gt fun l => ((succ _ _).mpr ((h.lt_succ _ _).mp l)).false)
  have gt := bare_strict F (show i < A.S i from (h.lt_succ _ _).mpr le_rfl)
  have long : Longer H (bump H (A.S i)) := by
    by_contra no
    have v : bareDue F (A.S i) = first F := dif_neg no
    rw [v] at gt
    exact gt.not_ge (bottom _ _)
  have v : bareDue F (A.S i) = R5WChart.empty F _ long true := dif_pos long
  rw [v]
  refine ⟨_,⟨?_,?_⟩,empty_pair F _ long⟩
  · unfold bareDue
    split
    · exact (empty_lt F _ _ _ _ _ _).mpr (.inl ((cast_strict H) ((succ _ _).mpr eq.le)))
    exact by_row F (by simp [row,first,R5WChart.empty,R5WChart.single,site])
  intro t l
  rcases below_empty l with rfl|⟨j,m,b,rfl,k⟩
  · exact bottom _ _
  have le : j ≤ bump H i := ((succ _ _).mp ((cast_strict H).lt_iff_lt.mp k)).trans eq.ge
  rw [bareDue,dif_pos (show Longer H (bump H i) from m.trans_le ((cast_strict H).monotone le))]
  rcases le.eq_or_lt with rfl|r
  · cases b
    · exact (empty_pair F _ m).1.le
    exact le_rfl
  exact ((empty_lt F _ _ _ _ _ _).mpr (.inl (cast_strict H r))).le

variable {F} {B : Rows H} {D : Five H (n+2)} {e : Num V → Event F}

def Timing (F : Source H n X) (e : Num V → Event F) :=
  Def H (up {nat} nat) (fun z => bareDue F z.2 ≤ e z.1)

theorem times (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (a : ∀ i, Adjacent (bareDue F i) (e i)) (b : ∀ i, Adjacent (e i) (bareDue F (A.S i))) :
    Timing F e ∧ Timing F (bareDue F ∘ A.S) := by
  letI := numOrder H
  have x : Term H {nat} (nat (V := V)) := .inl rfl
  have y := Term.snd H {nat (V := V)} (nat (V := V))
  constructor
  · refine (Def.mem (x.fst nat) y).neg.congr ?_
    rintro ⟨i,j⟩
    change ¬ i < j ↔ _
    rw [not_lt]
    exact ⟨fun l => ((bare_strict F).monotone l).trans (a i).1.le,
      fun l => (h.lt_succ _ _).mp ((bare_strict F).lt_iff_lt.mp (l.trans_lt (b i).1))⟩
  obtain ⟨s,q⟩ := RowMatrix.succ_graph names.frame h
  have step : Calc H {nat} A.S := (Def.entry (.const H (.old s.property)) (x.fst nat) y).congr
    fun _ => (q _ _).trans eq_comm
  refine (step.fst nat).bind (numbers H) (S := fun z => bareDue F z.1.2 ≤ bareDue F z.2) ?_
  exact (Def.mem (Term.snd H _ _) (y.fst nat)).neg.congr fun _ =>
    not_lt.trans (bare_strict F).le_iff_le.symm

theorem cursor {e : Num V → Event (vacant H n)} (time : Timing (vacant H n) e) (read : Calc H {old} B.clear) :
    Calc H (up {nat} old) (fun z => (B.bare D).cut (e z.1) z.2) := by
  letI := numOrder H
  let Γ := up (up {nat (V := V)} (old (V := V))) (nat (V := V))
  have i : Term H {nat} (nat (V := V)) := .inl rfl
  have x := Term.snd H {nat (V := V)} (old (V := V))
  have j := Term.snd H Γ (nat (V := V))
  have clear : Def H (up Γ nat) (fun z => z.2 < B.clear z.1.1.2) := by
    apply (R5WFreeze.Safe.below read).comp (fun z : ((Num V × Old V) × Num V) × Num V => (z.1.1.2,z.2))
    rintro _ (rfl|⟨⟨a,h⟩,rfl⟩)
    · exact j
    obtain rfl : a = old := h
    exact (x.fst nat).fst nat
  have ok : Def H (up Γ nat) (fun z => bareDue (vacant H n) z.2 ≤ e z.1.1.1) := by
    apply Def.comp time (fun z : ((Num V × Old V) × Num V) × Num V => (z.1.1.1,z.2))
    rintro _ (rfl|⟨⟨a,h⟩,rfl⟩)
    · exact j
    obtain rfl : a = nat := h
    exact ((i.fst old).fst nat).fst nat
  have lt : Def H (up Γ nat) (fun z => z.2 < z.1.2) := Def.mem j ((Term.snd H _ _).fst nat)
  refine (((clear.and ok).iff lt).all (numbers H)).congr ?_
  rintro ⟨⟨i,x⟩,j⟩
  change _ ↔ (B.bare D).cut (e i) x = j
  have spec (v) : v < (B.bare D).cut (e i) x ↔ v < B.clear x ∧ bareDue (vacant H n) v ≤ e i :=
    (B.bare D).slot _ _ _
  constructor
  · intro l
    exact le_antisymm (le_of_not_gt fun t => ((l _).mp ((spec _).mp t)).false)
      (le_of_not_gt fun t => ((spec _).mpr ((l _).mpr t)).false)
  rintro rfl v
  exact (spec v).symm

open R5WFreeze
variable [LinearOrder K] {k : Keys V K} {c : Num V × Old V → Num V}

theorem keys (read : Safe.LocalKey H k) (d : Calc H (up {nat} old) c) :
    Def H (up (up {nat} old) old) (fun z => k.value z.1.2 (c z.1) < k.value z.2 (c (z.1.1,z.2))) := by
  let Γ := up (up {nat (V := V)} (old (V := V))) (old (V := V))
  have i : Term H {nat} (nat (V := V)) := .inl rfl
  have r : Calc H Γ (fun z => c (z.1.1,z.2)) := by
    apply d.comp (fun z : (Num V × Old V) × Old V => (z.1.1,z.2))
    rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
    · exact Term.snd H _ _
    obtain rfl : j = nat := h
    exact (i.fst old).fst old
  refine (d.fst old).bind (numbers H) (S := fun z =>
    k.value z.1.1.2 z.2 < k.value z.1.2 (c (z.1.1.1,z.1.2))) ?_
  refine (r.fst nat).bind (numbers H) (S := fun z =>
    k.value z.1.1.1.2 z.1.2 < k.value z.1.1.2 z.2) ?_
  apply Def.comp read (fun z : (((Num V × Old V) × Old V) × Num V) × Num V =>
    (((z.1.1.1.2,z.1.2),z.1.1.2),z.2))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨_,rfl|⟨⟨j,h⟩,rfl⟩⟩,rfl⟩⟩,rfl⟩)
  · exact Term.snd H _ _
  · exact ((Term.snd H _ _).fst nat).fst nat
  · exact (Term.snd H _ _).fst nat
  obtain rfl : j = old := h
  exact (((Term.snd H _ _).fst old).fst nat).fst nat

variable [LinearOrder (Num V)] [Zero (Num V)]
theorem names (R : RawModel (Tests V)) (a : BareRun.Named H) (d : Calc H (up {nat} old) c) :
    Def H (up (up {nat} old) (mark (H := H))) (fun z => label R H z.1.2 (c z.1) = ↑z.2) := by
  refine (d.fst (mark (H := H))).bind (numbers H) (S := fun z => label R H z.1.1.2 z.2 = ↑z.1.2) ?_
  exact (Safe.consult_def R a (u := fun z : ((Num V × Old V) × O H) × Num V => z.1.1.2)
    (t := Prod.snd) (d := fun z => z.1.2) (((Term.snd H _ _).fst _).fst _) (Term.snd H _ _)
    ((Term.snd H _ _).fst _)).congr fun _ => (label_iff R).symm
end R5WEarly
