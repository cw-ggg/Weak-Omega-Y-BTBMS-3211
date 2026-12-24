import R5WSelectionRead
import R5WSelectionRun
import R5WFreeze
import R5WLimits

/-! 仅表的全域查询改用给定游标。事件、签发、算术和比较仍由原参数给出。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WSelection
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WFreeze
open R5WChart (Event)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {n : ℕ} {K : Type} [LinearOrder K] {u : Num V → Old V}
  {P : R5WChart.Source H n X} {D : Five H (n+2)}
  (names : BareRun.Named H) (adm : Admissible H u) (k : Keys V K) (p : Ranking H)
  (c : Event P → Old V → Num V)

def table := (origin R names adm).raw
  (fun e x => label R H x (c e x)) (fun e x => k.value x (c e x)) (fun _ => p.size)

/-- `R5WFreeze.data` 的游标参数只需满足 `Calc`。 -/
theorem data (r0 : Calc H (up {(R5WChart.events P D).code} old) (fun z => c z.1 z.2)) :
    TableData (R5WChart.events P D) (table R names adm k p c) := by
  let C := R5WChart.events P D
  have t : Term {C.code} C.code := .inl rfl
  apply Origin.data
  · refine (r0.fst mark).bind (numbers H) (S := fun z => R5WChoose.tag
      (label R H z.1.1.2 z.2) = z.1.2) ?_
    exact label_def R names (u := fun z : ((Event P × Old V) × O H) × Num V => z.1.1.2) (t := Prod.snd) (d := fun z : ((Event P × Old V) × O H) × Num V => z.1.2)
      (((Term.snd _ _).fst _).fst _) (Term.snd _ _) ((Term.snd _ _).fst _)
  let Δ := up (up {C.code} (old (V := V))) (old (V := V))
  have r : Calc H Δ (fun z => c z.1.1 z.2) := by
    apply r0.comp (fun z : (Event P × Old V) × Old V => (z.1.1,z.2))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact Term.snd _ _
    obtain rfl : j = C.code := hj
    exact (t.fst _).fst _
  refine (r0.fst old).bind (numbers H) (S := fun z => k.value z.1.1.2 z.2 <
    k.value z.1.2 (c z.1.1.1 z.1.2)) ?_
  refine (r.fst nat).bind (numbers H) (S := fun z => k.value z.1.1.1.2 z.1.2 <
    k.value z.1.1.2 z.2) ?_
  apply k.less.comp (fun z : (((Event P × Old V) × Old V) × Num V) × Num V => (((z.1.1.1.2,z.1.2),z.1.1.2),z.2))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨_,rfl|⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩⟩,rfl⟩)
  · exact Term.snd _ _
  · exact ((Term.snd _ _).fst _).fst _
  · exact (Term.snd _ _).fst _
  obtain rfl : j = old := hj
  exact (((Term.snd _ _).fst _).fst _).fst _

variable {M : Thin.Model true (n+1) V} {Q : R5WChart.Source M.toHeadData n X}
  {F : Five M.toHeadData (n+2)} {S : Setup (R5WChart.events Q F) M.toHeadData n K (O M.toHeadData)}
  {m : BareRun.Named M.toHeadData} {a : Admissible M.toHeadData u} {k : Keys V K}
  {f : Event Q → Old V → Num V} {g : U}

theorem physical (r : S.raw = table R m a k S.p f)
    (pr : OnSquares M (fun x y => S.p.rank x ≤ S.p.rank y)) (l : Safe.LocalKey M.toHeadData k)
    (read : ∀ e, Bare.Endpoint.Local.Calc M.toHeadData {old} (f e)) : R5WLimits.Physical M S := by
  refine ⟨pr,?_,?_⟩
  · intro b
    rw [r]
    have q := (Safe.stock R m a).and (Safe.name R m (read S.first) b)
    apply Safe.square
    exact (q.comp Prod.snd (by rintro _ rfl;exact Bare.Endpoint.Local.Term.snd _ _ _)).and (Safe.key l (read _))
  intro e _ b
  rw [r]
  apply Safe.square
  exact ((Safe.name R m (read e) b).comp Prod.snd (by rintro _ rfl;exact Bare.Endpoint.Local.Term.snd _ _ _)).and
    (Safe.key l (read _))
end
end R5WSelection
