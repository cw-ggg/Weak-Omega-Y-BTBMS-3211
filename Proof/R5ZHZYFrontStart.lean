import R5ZHZYScanActual
import R5ZHZYScanVisible
import R5ZHZYLRequest
import R5ZHZYScrRows
/-! 初切只读原始表。在单点序上直接计算，消去对预表运行的依赖。 -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace R5ZHZYFront
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5WLogic R5WPool R5WFreeze R5WBranches R5ZHZYScan
noncomputable section
variable {U K : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] [LinearOrder K]
  {R : RawModel (Tests V)} {names : BareRun.Named H} {u : Num V → Old V}
  {ad : Admissible H u} {keys : Keys V K}

structure Start (R : RawModel (Tests V)) (names : BareRun.Named H) {u : Num V → Old V}
    (ad : Admissible H u) (keys : Keys V K) where
  h : let A := R.toRaw; letI := numOrder H; KeyDecode.Numbers A
  D : letI := numOrder H; letI := numBot (H := H) h; Tails (Num V) (Old V)
  adm : letI := numOrder H; letI := numBot (H := H) h; D.admissible = Admissible H
  p : Ranking H

namespace Start
variable (F : Start R names ad keys)

abbrev cursor (R : RawModel (Tests V)) (names : BareRun.Named H) (x : Old V) :=
  firstIndex H ((rows R names).clear x)

theorem localFirst (R : RawModel (Tests V)) (names : BareRun.Named H) :
    Bare.Endpoint.Local.Calc H {old} (cursor R names) := by
  apply Safe.locate
  have bound : Bare.Endpoint.Local.Def H (up {old} nat)
      (fun z : Old V × Num V => smallLt H z.2 (num H 1)) :=
    Bare.Endpoint.Local.Def.mem (Bare.Endpoint.Local.Term.snd H _ _)
      (Bare.Endpoint.Local.Term.const H (.old (numeral H (num H 1)).property))
  apply ((Safe.below (Safe.clear_read R names)).and bound).congr
  letI := numOrder H
  exact fun _ => lt_min_iff.symm

def plan : Plan H R.toRaw Unit K (O H) where
  h := F.h
  D := F.D
  p := F.p
  slots := slots R names
  first := ()
  bottom _ := le_of_eq (Subsingleton.elim _ _)
  raw := (R5WCrossStep.origin R names ad).raw
    (fun _ x => label R H x (cursor R names x))
    (fun _ x => keys.value x (cursor R names x)) (fun _ => F.p.size)

abbrev raw := F.plan.raw ()
def empty (H : HeadData V) : Unit → Row H := fun _ => ⟨fun _ => False,fun _ => False⟩
abbrev W := F.plan.next (empty H)
abbrev pick := (F.W ()).take
abbrev live := (F.plan.T F.W ()).member
abbrev req (a : O H) (x : Old V) :=
  (R5WCrossStep.origin R names ad).source a x ∧ (a = zero H ∨ (F.W ()).keep a)

theorem run : F.plan.Runs F.W := fun e => F.plan.causal _ e fun t lt =>
  (lt.ne (Subsingleton.elim t e)).elim

theorem data : TableData (single H) F.plan.raw := by
  let C := single H
  have r0 : Calc H (up {C.code} old) (fun z => cursor R names z.2) := by
    apply Eval.comp (show Calc H {old} (cursor R names) from (localFirst R names).forget) Prod.snd
    rintro _ rfl;exact Term.snd _ _
  unfold plan
  dsimp only
  apply R5WRegister.Origin.data
  · refine (r0.fst mark).bind (numbers H) (S := fun z => R5WChoose.tag
      (label R H z.1.1.2 z.2) = z.1.2) ?_
    exact label_def R names (u := fun z : ((Unit × Old V) × O H) × Num V => z.1.1.2) (t := Prod.snd) (d := fun z : ((Unit × Old V) × O H) × Num V => z.1.2)
      (((Term.snd _ _).fst _).fst _) (Term.snd _ _) ((Term.snd _ _).fst _)
  let Δ := up (up {C.code} (old (V := V))) (old (V := V))
  have r : Calc H Δ (fun z => cursor R names z.2) := by
    apply Eval.comp (show Calc H {old} (cursor R names) from (localFirst R names).forget) Prod.snd
    rintro _ rfl;exact Term.snd _ _
  refine (r0.fst old).bind (numbers H) (S := fun z => keys.value z.1.1.2 z.2 <
    keys.value z.1.2 (cursor R names z.1.2)) ?_
  refine (r.fst nat).bind (numbers H) (S := fun z => keys.value z.1.1.1.2 z.1.2 <
    keys.value z.1.1.2 z.2) ?_
  apply keys.less.comp (fun z : (((Unit × Old V) × Old V) × Num V) × Num V => (((z.1.1.1.2,z.1.2),z.1.1.2),z.2))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨_,rfl|⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩⟩,rfl⟩)
  · exact Term.snd _ _
  · exact ((Term.snd _ _).fst _).fst _
  · exact (Term.snd _ _).fst _
  obtain rfl : j = old := hj
  exact (((Term.snd _ _).fst _).fst _).fst _

theorem visible : Plan.Visible (single H) F.W := by
  apply Plan.next_visible F.data names F.adm
  constructor <;> exact (Def.eq (Term.const H.height) (Term.const H.height)).neg.congr
    fun _ => iff_false_intro (not_not.mpr rfl)

theorem pick_def : Def V {old} F.pick := F.visible.atCut ()

theorem live_def : Def V {old} F.live := by
  apply (F.visible.table F.data).member.comp (fun x => ((),x))
  rintro _ (rfl|⟨⟨j,_⟩,rfl⟩)
  · exact .inl rfl
  exact Term.const (j ())

variable {a : O H} {r x : Old V}
theorem present (p : F.pick x) : F.live x := Plan.present F.run p

theorem signed (a : O H) (r x : Old V) (c : R5WCrossStep.Child R H a r x) :
    F.raw.name x = ↑a := R5WCrossStep.first_label R c fun _ _ l _ t => R5WFreeze.init R names l t

theorem pool_iff (a : O H) (x : Old V) : F.live x ∧ F.raw.name x = ↑a ↔
    ∃ r, F.req a r ∧ R5WCrossStep.Child R H a r x := by
  constructor
  · rintro ⟨m,t⟩
    obtain ⟨b,r,s,c⟩ := m.1.1 rfl
    obtain rfl := WithBot.coe_eq_coe.mp ((F.signed b r x c).symm.trans t)
    refine ⟨r,⟨s,?_⟩,c⟩
    rcases m.2 rfl with e|⟨v,k,e⟩
    · exact .inl (WithBot.coe_eq_coe.mp (t.symm.trans e))
    exact .inr ((WithBot.coe_eq_coe.mp (e.symm.trans t)) ▸ k)
  rintro ⟨r,⟨s,d⟩,c⟩
  have n := F.signed a r x c
  refine ⟨⟨⟨fun _ => ⟨a,r,s,c⟩,fun t l => ((F.plan.bottom t).not_gt l).elim⟩,fun _ => ?_⟩,n⟩
  exact d.elim (fun z => .inl (z ▸ n)) (fun p => .inr ⟨_,p,n⟩)

theorem chosen (pos : zero H < a) (q : F.req a r) :
    F.pick r ∧ F.raw.name r < ↑a ∧ ∀ i b, Slot R H r i b → b < a := by
  obtain ⟨_,y,t,_,i,h⟩ := q.1.resolve_left fun z => pos.ne' z.1
  exact Plan.enrolled F.run (q.2.resolve_left pos.ne') ⟨y,t,i,h⟩

theorem base : F.plan.base F.W () = F.raw := by
  dsimp only [Plan.base,raw]
  generalize F.plan.raw () = t
  cases t
  congr 1
  funext x
  exact propext ⟨fun m => m.1 rfl,fun b => ⟨fun _ => b,fun u h => (h.ne (Subsingleton.elim _ _)).elim⟩⟩

theorem protect (x : Old V) (pick : F.pick x) : R5ZHZYL.Protected F.h F.raw F.D x := by
  have r := Plan.take F.run () x
  have b := F.base
  let Z := F.raw
  let A := R.toRaw
  let p := F.p
  have h0 := F.h
  let J := F.D
  letI := numOrder H
  letI := numBot (H := H) h0
  have one (a) (h : Occurs J p A Z a x) : R5ZHZYL.Protected h0 Z J x := by
    obtain ⟨d,c,rfl⟩ := hit_bad h0 p _ _ _ J h
    intro y lt small bad
    rw [(c.2.1 ⊥).2] at bad
    obtain ⟨i,_,q,t⟩ := h
    apply small.not_ge
    apply p.sizeFirst
    rcases h0.pred i with rfl|⟨j,rfl⟩
    · exact ((q _ _ t).1 rfl).2 y bad
    obtain ⟨_,_,step⟩ := (q _ _ t).2 j rfl
    exact step.2 y ⟨bad,lt.trans step.1.2⟩
  rcases r.mp pick with ⟨a,_,t⟩|⟨a,_,t⟩
  · rw [b] at t;exact one _ t
  unfold Plan.hit at t
  rw [b] at t;exact one _ t
end Start
end
end R5ZHZYFront
