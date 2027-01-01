import R5ZHZYMExact
/-! 由空付费域上的解提取实际中切，再接合任意后续价格和布局。 -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace R5ZHZYM
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R5WDescent R5WRegister R5WFreeze
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5ZHZYFront R5ZHZYScan R5ZHZYScan.Times R5ZHZYCover R5ZHZYCore
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {M : Bare.Ground V} {k : ℕ}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  (X : Base M R k)
local notation "H₀" => M.toHeadData
open R5ZHZYTrace (Tab Run Expressed)
variable {m b : ℕ} {z : Old V}
  (Y : Mid X.pre.pick) (ok : ∀ i, (R5ZHZYScr.screen m b).pass (Tests V) (X.d i))
  (pi : (Num V → WithBot X.C) → O M.toHeadData)
variable (p : R5ZHZYL.Prices (M:=M) (Request.mk X Y).audit (quota (Request.mk X Y) ok) pi)
  (L : Layout (Price.index (Request.mk X Y).audit (quota (Request.mk X Y) ok) pi))

theorem compatible : Common (blank X) (assemble (Request.mk X Y) ok pi p L) := by
  refine ⟨rfl,?_⟩
  intro W Z e f cursor firsts agree
  refine equalNext (blank X).plan (assemble (Request.mk X Y) ok pi p L).plan W Z e f rfl rfl rfl ?_ firsts agree
  let raw := fun t : Old V → Num V => (R5WCrossStep.origin R X.names X.ad).raw
    (fun _ : Unit => fun x => label R H₀ x (t x))
    (fun _ x => X.k.value x (t x)) (fun _ => (R5WCrossSize.rank R X.names X.p).size) ()
  exact congrArg raw cursor

abbrev rows (T : Tab H₀ (k+1)) := (clock X).rows T
abbrev bareRows (T : Tab H₀ (k+1)) := readBare (blank X).code (rows X T)

structure Solved (z : Old V) (T : Tab H₀ (k+1)) : Prop where
  program : ∃ f, Correct (blank X) (clock X) f z ∧ Run (rules H₀ f (k+1)) z T
  valid : Valid (blank X) (rows X T)
  start_row : rows X T (blank X).startCut = X.pre.W ()
  middle_row : rows X T (middle (blank X).code) = X.pre.middle (bareRows X T)
  expressed : ∀ e, e ≤ middle (blank X).code → Expressed T (rows X T e).take

theorem solve (raw : Raw X z) : ∃ T, Solved X z T := by
  obtain ⟨f,h,T,r,v,s,q,_⟩ := R5ZHZYCore.front M X.gl raw
  refine ⟨T,⟨f,h,r⟩,⟨v,s⟩,?_,?_,fun e l => q e ((range X e).mpr l)⟩
  · have t := (s _ (fm _).le).trans (first_eq (blank X) _)
    rw [start X] at t
    exact t
  have t := (s _ le_rfl).trans (middle_eq (blank X) _ (s _ (fm _).le))
  rw [start X] at t
  exact t

variable {X} {T : Tab M.toHeadData (k+1)}

theorem Solved.trace (r : Solved X z T) (e) (l : e ≤ middle (blank X).code) (a : Old V) :
    R5HighFuse.Trace a (rows X T e).take :=
  r.program.choose_spec.2.trace (r.expressed e l) a

def Solved.mid (r : Solved X z T) : Mid X.pre.pick := by
  apply X.pre.fromTrace (bareRows X T) r.program.choose_spec.2
  rw [← r.middle_row]
  exact r.expressed _ le_rfl

theorem Solved.chosen (r : Solved X z T) : r.mid.chosen = (X.pre.middle (bareRows X T)).take := rfl

theorem Solved.consistent (r : Solved X z T) :
    let B := assemble (Request.mk X Y) ok pi p L
    ∀ W, Valid B W → W (middle B.code) = X.pre.middle (bareRows X T) := by
  intro B W v
  exact (common_middle (compatible X Y ok pi p L) r.valid v).symm.trans r.middle_row

/-- 即使布局不给裸位戳图，每个前段实切仍有来自同一解表的选位旧迹。 -/
theorem Solved.later_trace (r : Solved X z T) :
    let B := assemble (Request.mk X Y) ok pi p L
    ∀ W, Valid B W → ∀ e, e ≤ middle B.code → ∀ a, R5HighFuse.Trace a (W e).take := by
  intro B W v e l a
  have c := compatible X Y ok pi p L
  rcases l.eq_or_lt with rfl|t
  · rw [common_middle c.flip v r.valid]
    exact r.trace _ le_rfl a
  obtain ⟨f,s,_,q⟩ := matchAt c.flip v r.valid e t
  rw [q]
  exact r.trace f s.le a

theorem Solved.pointwise (r : Solved X z T) :
    let B := assemble (Request.mk X Y) ok pi p L
    ∀ G : Chart B.code, B.layout = G.layout →
    ∀ W, Valid B W → readBare B.code W = bareRows X T := by
  intro B G eq W v
  exact (exact_bare (chart X) G rfl eq (compatible X Y ok pi p L) r.valid v).symm

variable (X)
/-- 先给出中切。此后任意屏检、价格和布局得到的前段解都具有这一选位。 -/
theorem select (raw : Raw X z) : ∃ Y : Mid X.pre.pick,
    ∀ {m b : ℕ} (ok : ∀ i, (R5ZHZYScr.screen (m+1) b).pass (Tests V) (X.d i)),
    let A : Front M R k := ⟨X,Y⟩
    ∀ pi (p : R5ZHZYL.Prices (M:=M) A.audit (quota A ok) pi)
      (L : Layout (Price.index A.audit (quota A ok) pi)),
      Middle (assemble A ok pi p L) := by
  obtain ⟨T,r⟩ := solve X raw
  refine ⟨r.mid,?_⟩
  intro m b ok A pi p L W v t
  exact (congrArg Row.take (r.consistent r.mid ok pi p L W ⟨v,t⟩)).trans r.chosen.symm

end
end R5ZHZYM
