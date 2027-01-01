import R5ZHZYCoreLocal
import R5ZHZYScan
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace R5ZHZYCore
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle BoundedDef
open OneY.PairPTO.ACA Second R5WDescent R5ZHZYScan R5ZHZYScan.Times
open R5ZHZYTrace (Run Tab)
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k b : ℕ}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d : Num V → Num V} {u : Num V → Old V} {X : Input H R d u (k+1) b}


omit [LinearOrder (Num V)] [Zero (Num V)] in
/-- 实切的带标记对象查询由同一表的一条带参数旧式表达。 -/
theorem Schedule.expressed {E : Type} [LinearOrder E] {C : Events V E} {L : E → Prop}
    {r : ℕ} (A : Schedule H C L r) (stamp : Stamped C) (T : Tab H r) {e : E} (v : L e)
    (j : ℕ) : R5ZHZYTrace.Expressed T (fun x => ∃ y, Graph.Pair (part V) y (obj H (digit H j)) x ∧
      A.bits T (C.code e) y) := by
  let s : Old V → R5HighFuse.Vec V 2 := fun x => Fin.cons x (R5ZHZYTrace.vec (A.tick e))
  have x : Var s id := ⟨0,fun _ => rfl⟩
  have q : Var s (fun _ => obj H (A.tick e)) := ⟨1,fun _ => rfl⟩
  have p : Rep s (fun _ => R5ZHZYTrace.spread T) (fun x => ∃ y, key H j x = y ∧
      R5ZHZYTrace.spread T (A.block e) (R5ZHZYTrace.vec (A.tick e)) y) :=
    Rep.ex ((Rep.keyEq H j x.up (.here _)).and (Rep.row _ q.up (.here _)))
  obtain ⟨f,h⟩ := p
  refine ⟨1,f,R5ZHZYTrace.vec (A.tick e),fun x => (h x).trans ?_⟩
  exact exists_congr fun _ => and_congr NameCode.pair_eq
    ((R5ZHZYTrace.spread_at ..).trans (A.bits_at stamp T e v _).symm)

/-- 一张可读前表足以校验中切。不需要外部良基性。 -/
theorem middle_of_front {v : X.E → Row H} (r : Plan.Visible X.layout.events v)
    (s : ∀ e, e ≤ middle X.code → v e = X.plan.next v e)
    (m : (v (middle X.code)).take = X.mid) : Middle X := by
  intro w t q
  have d : Def V {X.layout.events.code} (fun e => w e = v e) := by
    refine (((t.keep.iff r.keep).all (bounded H)).and ((t.take.iff r.take).all (olds H))).congr ?_
    intro e
    constructor
    · rintro ⟨a,b⟩
      exact congrArg₂ Row.mk (funext fun i => propext (a i)) (funext fun x => propext (b x))
    intro h
    simp [h]
  have v0 : Term {X.layout.events.code} X.layout.events.code := .inl rfl
  have l : Def V {X.layout.events.code} (fun e => e ≤ middle X.code) :=
    (Def.mem (Term.const (X.layout.events.code (middle X.code))) v0).neg.congr
      fun e => (not_congr (X.layout.stamp _ e)).trans not_lt
  have eq := X.layout.stamp.induction H (l.imp d) (fun e ih a =>
    (q e a).trans ((X.plan.causal w e (fun t k => ih t k (k.le.trans a))).trans (s e a).symm))
  rw [eq _ le_rfl,m]

variable (M : Bare.Ground V) (g : Bare.Global M.toHeadData (k+2))
  {B : Input M.toHeadData R d u (k+1) b} {D : Clock B} {z : Old V}
include g

/-- 中切验证以前即可先解出初切、全部内部裸切、中切，并在任意旧集上取迹。 -/
theorem front (raw : RawData D z) :
    ∃ f, Correct B D f z ∧ ∃ T : Tab M.toHeadData (k+1), Run (rules M.toHeadData f (k+1)) z T ∧
      Plan.Visible B.layout.events (D.rows T) ∧
      (∀ e, e ≤ middle B.code → D.rows T e = B.plan.next (D.rows T) e) ∧
      (∀ e, before B.code 0 e → R5ZHZYTrace.Expressed T (D.rows T e).take) ∧
      ((D.rows T (middle B.code)).take = B.mid → Runs B (D.bits T) ∧ B.Prefix (D.rows T)) := by
  obtain ⟨f,h⟩ := raw.pieces.correct
  obtain ⟨T,r,_⟩ := R5ZHZYTrace.finite_blocks M g (rules _ f (k+1)) z
  have v := D.visible r.readable
  have eq (e) (l : e ≤ middle B.code) : D.rows T e = B.plan.next (D.rows T) e := by
    have p : before B.code 0 e := l.eq_or_lt.elim (fun a => a.symm ▸ (show before B.code 0 (middle B.code) from trivial))
      (fun a => earlier B.code a (by trivial))
    exact Plan.decode B.layout.stamp _ e (step h r.solves e p fun t => (l.not_gt t).elim)
  exact ⟨f,h,T,r,v,eq,fun _ m => D.expressed B.layout.stamp T m 1,
    fun m => start h (middle_of_front v eq m) r⟩

/-- 所有内部长度共用同一旧部公式，并保留模型中的完整带表查询接口。 -/
theorem execute (raw : RawData D z) (mid : Middle B) :
    ∃ f, Correct B D f z ∧ ∃ T : Tab M.toHeadData (k+1), Run (rules M.toHeadData f (k+1)) z T ∧
      Runs B (D.bits T) ∧ B.Prefix (D.rows T) ∧
      ∃ w, B.Done w ∧ ∀ e, before B.code 0 e → w e = D.rows T e := by
  obtain ⟨f,h⟩ := raw.pieces.correct
  exact ⟨f,h,solve M g h mid⟩

/-- 与 `R5ZHZYScan.Prepare` 直接衔接，外层 `Low` 已由 `B.step_low` 给出。 -/
theorem core (raw : RawData D z) (mid : Middle B) (bound : InGrid B) :
    ∃ w, B.CoreGraph w ∧ (B.decode w (middle B.code)).take = B.mid := by
  obtain ⟨f,h⟩ := raw.pieces.correct
  exact graph M g bound h mid
end
end R5ZHZYCore
