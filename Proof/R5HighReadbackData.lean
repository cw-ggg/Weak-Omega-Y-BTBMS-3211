import R5HighRootSlice
import R5HighSendStock
import R5WReselectBodyMake
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 10000
namespace R5HighReadback
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze
open R5WCrossStep (Below Valid)
open R5WTerminal (Has Chain Inherit lenAt kid Output markHigh)
noncomputable section
variable {U K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} [LinearOrder K]
  {x y r t f : Old V} {z w i j : Num V} {a b : O H}
  {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V} {A₀ : Raw (Tests V)}
  (M : R5HighRoot.Request R H A d A₀) (keys : Keys V K)

open R5HighCuts R5WChoose

/-- 首切只读清根段和单个字位。 -/
theorem cut_local : Bare.Endpoint.Local.Calc H {old} M.cut := by
  have q := Safe.below (Safe.clear_read R M.names)
  letI := numOrder H
  apply Safe.locate
  have t : Bare.Endpoint.Local.Def H (up {old (V := V)} nat) (fun z => z.2 < num H 1) :=
    Bare.Endpoint.Local.Def.mem (Bare.Endpoint.Local.Term.snd H _ _)
      (Bare.Endpoint.Local.Term.const H (.old (numeral H (num H 1)).property))
  exact (q.and t).congr fun _ => lt_min_iff.symm

theorem cut_read : Calc H {old} M.cut := by
  have h := (clear_read R M.names).fst (nat (V := V))
  letI := numOrder H
  refine h.bind (numbers H) (S := fun z => min z.2 (num H 1) = z.1.2) ?_
  have a := Term.snd (up {old (V:=V)} (nat (V := V))) (nat (V := V))
  have b := (Term.snd {old (V:=V)} (nat (V := V))).fst (nat (V := V))
  have c := Term.const (Γ:=up (up {old (V:=V)} (nat (V := V))) (nat (V := V))) ((nat (V := V)) (num H 1))
  exact (((Def.mem c a).neg.and (Def.eq a b)).or ((Def.mem c a).and (Def.eq c b))).congr
    fun v => by
      change (¬ num H 1 < v.2) ∧ v.2.val = v.1.2.val ∨ num H 1 < v.2 ∧ (num H 1).val = v.1.2.val ↔ _
      simp only [Subtype.val_inj]
      rcases le_or_gt v.2 (num H 1) with h|h
      · simp [h.not_gt,min_eq_left h]
      simp [h,min_eq_right h.le]

theorem data : TableData (single H) (fun _ => M.raw keys) := by
  let C := single H
  have t : Term {C.code} C.code := .inl rfl
  have cut : Calc H (up {C.code} old) (fun z => M.cut z.2) := (cut_read M).comp Prod.snd (by rintro _ rfl; exact Term.snd _ _)
  apply Origin.data
  · refine (cut.fst mark).bind (numbers H) (S := fun z => R5WChoose.tag
      (label R H z.1.1.2 z.2) = z.1.2) ?_
    exact label_def R M.names (u := fun z : ((Unit × Old V) × O H) × Num V => z.1.1.2) (t := Prod.snd) (d := fun z : ((Unit × Old V) × O H) × Num V => z.1.2)
      (((Term.snd _ _).fst _).fst _) (Term.snd _ _) ((Term.snd _ _).fst _)
  let Δ := up (up {C.code} (old (V := V))) (old (V := V))
  have r : Calc H Δ (fun z => M.cut z.2) := by
    apply cut.comp (fun z : (Unit × Old V) × Old V => (z.1.1,z.2))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact Term.snd _ _
    obtain rfl : j = C.code := hj
    exact (t.fst _).fst _
  refine (cut.fst old).bind (numbers H) (S := fun z => keys.value z.1.1.2 z.2 <
    keys.value z.1.2 (M.cut z.1.2)) ?_
  refine (r.fst nat).bind (numbers H) (S := fun z => keys.value z.1.1.1.2 z.1.2 <
    keys.value z.1.1.2 z.2) ?_
  apply keys.less.comp (fun z : (((Unit × Old V) × Old V) × Num V) × Num V => (((z.1.1.1.2,z.1.2),z.1.1.2),z.2))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨_,rfl|⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩⟩,rfl⟩)
  · exact Term.snd _ _
  · exact ((Term.snd _ _).fst _).fst _
  · exact (Term.snd _ _).fst _
  obtain rfl : j = old := hj
  exact (((Term.snd _ _).fst _).fst _).fst _


theorem readable : Slice.Readable {(single H).code} (fun _ => M.slice keys) := by
  let Q := M.inputs
  have w := data M keys
  have u : Term {(single H).code} (single H).code := .inl rfl
  constructor
  · intro Y Δ π m a v
    exact (Def.eq (Term.const H.height) (Term.const H.height)).congr fun _ => iff_true_intro rfl
  · intro Y Δ π m x t
    exact w.cell M.names M.h Q.p (e:=π) (x:=x) (a:=fun _ => ↑(zero H))
      (m.term u) t (old_tag (a:=fun _ => zero H) (Term.const _)) M.F M.adm
  · intro Y Δ π m a x v t
    exact w.cell M.names M.h Q.p (e:=π) (x:=x) (a:=fun z => ↑(a z))
      (m.term u) t (old_tag v) M.F M.adm
  intro Y Δ π m a x v t
  have z : Eval V Δ mark (fun y => tag ((M.raw keys).name (x y))) := by
    apply w.label.comp (fun y => (π y,x y))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact t
    obtain rfl : j = (single H).code := hj
    exact m.term u
  refine (tag_lt (a := fun y => (M.raw keys).name (x y))
    (b := fun y => (↑(a y) : Label H)) z (old_tag v)).and (allNum H ?_)
  intro Z Θ σ h j l
  refine allOrd ?_
  intro B Λ ρ r b w
  exact (Q.slots.read (r := x ∘ σ ∘ ρ) (n := j ∘ ρ) (a := b)
    ((h.trans r).term t) (r.term l) w).imp (lt_mark (x := b) (y := a ∘ σ ∘ ρ) w ((h.trans r).term v))

end
end R5HighReadback
