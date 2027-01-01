import R5ZHZYScan
import R5ZHZYLBoxes
/-! 固定价测试和旧集限制，沿用 R5WFreezePrices、R5WFreezeWindow。 -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace R5ZHZYPanel
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark mark_inj)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
open R5WArrivals R5WFreeze R5ZHZYScan R5ZHZYScan.Times
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {m b : ℕ} {d : Num V → Num V} {u : Num V → Old V} (X : Input H R d u m b)

theorem priority (s : Eval H {old} mark X.p.code) :
    Square V (fun x y => X.cost.rank x ≤ X.cost.rank y) := by
  apply R5ZHZYScan.square H
  have d := R5WFreeze.Safe.compare (R5WCrossSize.cost R X.names)
  have a := R5WFreeze.Safe.converse (P := fun x y => X.cost.size x < X.cost.size y) d
  have b := R5WFreeze.Safe.converse (P := fun x y => X.p.code x < X.p.code y) (R5WFreeze.Safe.compare s)
  refine (d.or ((d.neg.and a.neg).and b.neg)).congr ?_
  intro z
  rw [Ranking.rank,Ranking.rank,Prod.Lex.le_iff,ofLex_toLex,ofLex_toLex]
  change _ ↔ _ ∨ _ ∧ X.p.code z.1 ≤ X.p.code z.2
  simp only [not_lt]
  exact or_congr Iff.rfl (and_congr ⟨fun v => le_antisymm v.2 v.1,fun v => ⟨v.ge,v.le⟩⟩ Iff.rfl)

open R5WPrices (normal)
open R5ZHZYCover (decoder)
theorem threshold (y : X.Y.Occ) (side : Bool) : ∃ t, Def H (up {old} nat) t ∧
    ∀ z : X.Y.Occ, t z.val ↔ X.code z < X.code y ∨ X.code z = X.code y ∧ side = true := by
  let Γ := up {old (V := V)} (nat (V := V))
  let x := fun v : Old V × Num V => normal R decoder H X.P.height v.1 (R.S v.2)
  let t := fun _ : Old V × Num V => normal R decoder H X.P.height y.val.1 (R.S y.val.2)
  have d : Term H {old} (old (V := V)) := .inl rfl
  have l : Calc H Γ (fun v => R.S v.2) := R5WKeys.apply_test R X.names Raw.PR.id.succ
    (Eval.number H (a := Prod.snd) (Term.snd H _ _))
  have u := Safe.letters R decoder X.names X.P (x := fun v : (Old V × Num V) × Num V => v.1.1)
    (y := fun _ => y.val.1) ((d.fst nat).fst nat) (Term.const H (.old y.val.1.property))
    (l.fst nat) (Eval.constant H (R.S y.val.2)) (Eval.number H (a := Prod.snd) (Term.snd H _ _))
  have lt := R5WKeys.PairTest.first R X.names (s := x) (t := t) u
  have same := R5WKeys.PairTest.all_eq H (s := x) (t := t) u
  refine ⟨_,lt.or (same.and (Def.constProp H (side = true))),fun z => ?_⟩
  exact or_congr (X.rate.compare z y).symm (and_congr (X.rate.same z y).symm Iff.rfl)

theorem bare_bound (k : Num V) (h : R5WChart.Longer H k) (s : Bool) :
    Def H {nat} (fun i => bareDue X.code i ≤ bare X.code k h s) := by
  have r : Calc H {nat} (bump H) := by
    have e : bump H = R.S := by
      funext i
      have t (j) : j < bump H i ↔ j < R.S i := by
        rw [← (R5WPool.cast_order R X.names).lt_iff_lt,bump_cast,lt_next_iff,
          (R5WPool.cast_order R X.names).le_iff_le,R5WBlocks.lt_next]
      exact le_antisymm (le_of_not_gt fun a => ((t _).mp a).false) (le_of_not_gt fun a => ((t _).mpr a).false)
    rw [e]
    exact R5WKeys.apply_test R X.names Raw.PR.id.succ (Eval.number H (a := id) (.inl rfl))
  let F := X.code
  letI := numOrder H
  have v : Def H {nat} (fun i => bump H i < k) := by
    refine r.bind (numbers H) (S := fun z => z.2 < k) ?_
    exact Def.mem (Term.snd H _ _) (Term.const H (.old (numeral H k).property))
  have cmp (i) : bareDue F i ≤ bare F k h s ↔ bump H i < k ∨ bump H i = k ∧ s = true := by
    unfold bareDue
    split
    · rw [← not_lt,bare_lt,(cast_strict H).lt_iff_lt,(cast_strict H).injective.eq_iff]
      cases s <;> simp only [Bool.false_lt_true,and_true,Bool.false_eq_true,and_false,or_false,lt_self_iff_false]
      · exact (not_congr le_iff_lt_or_eq.symm).trans not_le
      exact not_lt.trans le_iff_lt_or_eq
    next w =>
      have t : bump H i < k := (cast_strict H).lt_iff_lt.mp ((not_lt.mp w).trans_lt h)
      exact iff_of_true (bottom ..) (.inl t)
  have eq : Def H {nat} (fun i => bump H i = k) := by
    refine r.bind (numbers H) (S := fun z => z.2 = k) ?_
    exact (Def.eq (Term.snd H _ _) (Term.const H (.old (numeral H k).property))).congr fun _ => Subtype.val_inj
  exact (v.or (eq.and (Def.constProp H (s = true)))).congr fun i => (cmp i).symm

theorem early {e : X.E} (l : e ≤ middle X.code) : Calc H {old} (X.cursor e) := by
  have bound : Def H {nat} (fun i => bareDue X.code i ≤ e) := by
    rcases cases_cut X.code e with rfl|⟨k,h,s,rfl⟩|rfl|⟨y,s,rfl⟩|rfl
    · exact (show Def H {nat} (fun i => smallLt H i (num H 1)) from Def.mem (.inl rfl)
        (Term.const H (.old (numeral H (num H 1)).property))).congr fun _ => (Layout.first_due _).symm
    · exact bare_bound X k h s
    · exact (Def.constProp H True).congr fun _ => iff_of_true trivial (bare_before ..).le
    · exact (l.not_gt (low_paid ..)).elim
    exact (l.not_gt (ml _)).elim
  apply Safe.locate
  exact ((Safe.below (Safe.clear_read R X.names)).and (bound.comp Prod.snd
    (by rintro _ rfl;exact Term.snd H _ _))).congr fun _ => (X.layout.early X.rising l _ _).symm

theorem cursor (mid : ∀ s, Window s X.mid) (s : Old V) (e : X.E) : Safe.ReadOn H s (X.cursor e) := by
  by_cases h : e ≤ middle X.code
  · exact ⟨_,early X h,fun _ _ => rfl⟩
  obtain ⟨c,bits⟩ := mid s
  have t : Def H {old} (fun x => Mem (part V) x c) := Def.mem (.inl rfl) (Term.const H (.old c.property))
  have active := (t.fst nat).and (Safe.active R X.names)
  have clear := Safe.below (Safe.clear_read R X.names)
  have test (x) (m : Mem (part V) x s) (i) : Mem (part V) x c ∧ (R5WFreeze.rows R X.names).active x i ↔ X.Y.active x i := by
    rw [bits _ m]
    by_cases a : X.mid x
    · simp [Input.Y,R5WChart.Rows.active,R5ZHZYScan.trim,a]
    simp only [Input.Y,R5WChart.Rows.active,R5ZHZYScan.trim,a,if_false,false_and,false_iff]
    letI := numOrder H
    exact fun q => q.1.not_gt q.2
  let B := X.Y
  let D := R5WFreeze.rows R X.names
  let L := X.layout
  have inc := X.rising
  rcases cases_cut X.code e with rfl|⟨k,w,a,rfl⟩|rfl|⟨y,a,rfl⟩|rfl
  · exact (h (bottom ..)).elim
  · exact (h (high_bare ..).le).elim
  · exact (h le_rfl).elim
  · obtain ⟨q,read,spec⟩ := threshold X y a
    letI := numOrder H
    refine Safe.localize (clear.or (active.and read)) ?_
    intro x m i
    change i < B.clear x ∨ (Mem (part V) x c ∧ D.active x i) ∧ q (x,i) ↔ i < L.cut inc (paid _ y a) x
    rw [test _ m _]
    constructor
    · rintro (l|⟨l,v⟩)
      · have le := L.mono inc x (not_le.mp h).le
        rw [Layout.middle_cut] at le
        exact l.trans_le le
      exact (L.positive inc ⟨(x,i),l⟩ y a).mpr ((spec ⟨(x,i),l⟩).mp v)
    intro l
    apply or_iff_not_imp_left.mpr
    intro ne
    have w : B.active x i := ⟨le_of_not_gt ne,((L.slot inc _ _ _).mp l).1⟩
    exact ⟨w,(spec ⟨(x,i),w⟩).mpr ((L.positive inc ⟨(x,i),w⟩ y a).mp l)⟩
  letI := numOrder H
  refine Safe.localize (clear.or active) ?_
  intro x m i
  change i < B.clear x ∨ Mem (part V) x c ∧ D.active x i ↔ i < L.cut inc (last _) x
  rw [test _ m _,Layout.finish]
  exact ⟨fun a => a.elim (fun l => l.trans_le (B.le _)) And.right,
    fun a => or_iff_not_imp_left.mpr (fun l => ⟨le_of_not_gt l,a⟩)⟩
end
end R5ZHZYPanel
