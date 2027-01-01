import R5ZHZYCoreClock
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5ZHZYCore
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle BoundedDef
open OneY.PairPTO.ACA Second R5ZHZYTrace R5WLogic R5WDescent R5ZHZYScan
open R5HighFuse (Tables Form All mask)
open R5ZHZYScan.Times
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k b : ℕ}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} {d : Num V → Num V} {u : Num V → Old V}
  (X : Input H R d u (k+1) b)

abbrev Clock := Schedule H X.layout.events (before X.code 0) (k+1)

/-- 中切和此前的验算仅使用可见部分解。 -/
def Middle := ∀ W, Plan.Visible X.layout.events W →
  (∀ e, e ≤ middle X.code → W e = X.plan.next W e) → (W (middle X.code)).take = X.mid

variable (D : Clock X)

/-- 进入付费段以后才允许从过去取出中切。 -/
def Correct (f : Form 1 1 3) (z : Old V) := ∀ e, before X.code 0 e → ∀ S : Tables V 1 1,
  (middle X.code < e → (D.unpack S (middle X.code)).take = X.mid) → ∀ x,
  f.holds (All V) S (args (D.name e) x z) ↔ X.step (D.oracle S) (X.layout.events.code e) x

variable {X D} {f : Form 1 1 3} {z : Old V} {B : Tab H (k+1)}

theorem same_step {e : X.E} {P Q : Bits V}
    (a : ∀ t, t < e → Plan.unpack H X.layout.events P t = Plan.unpack H X.layout.events Q t)
    (x : Old V) : X.step P (X.layout.events.code e) x ↔ X.step Q (X.layout.events.code e) x := by
  unfold Input.step Plan.wire
  exact exists_congr fun t => and_congr_right fun eq => by
    obtain rfl := Schedule.injective X.layout.stamp eq
    rw [X.plan.causal _ _ a]

def Runs (X : Input H R d u (k+1) b) (P : Bits V) := ∀ e, before X.code 0 e → ∀ x,
  P (X.layout.events.code e) x ↔ X.step (prior V P (X.layout.events.code e)) (X.layout.events.code e) x

theorem step (c : Correct X D f z) (r : Solves (rules H f (k+1)) z B)
    (e : X.E) (v : before X.code 0 e)
    (m : middle X.code < e → (D.rows B (middle X.code)).take = X.mid) (x : Old V) :
    D.bits B (X.layout.events.code e) x ↔
      X.step (prior V (D.bits B) (X.layout.events.code e)) (X.layout.events.code e) x := by
  have prev (t : X.E) (l : t < e) := D.previous X.layout.stamp B (earlier X.code l (Times.grows _ v)) v l
  have h (l : middle X.code < e) : (D.unpack (D.past B e) (middle X.code)).take = X.mid := by
    rw [prev _ l,m l]
  refine (D.bits_at X.layout.stamp B e v x).trans ((cell r _ _ x).trans
    ((c e v (D.past B e) h x).trans (same_step ?_ x)))
  intro t l
  refine (prev t l).trans ?_
  simp only [Schedule.rows,Plan.unpack,prior,(X.layout.stamp t e).mpr l,true_and]

theorem start (c : Correct X D f z) (mid : Middle X) (r : Run (rules H f (k+1)) z B) :
    Runs X (D.bits B) ∧ X.Prefix (D.rows B) := by
  have v := D.visible r.readable
  have h : (D.rows B (middle X.code)).take = X.mid := by
    apply mid _ v
    intro e l
    have p : before X.code 0 e := l.eq_or_lt.elim (fun a => a.symm ▸ (show before X.code 0 (middle X.code) from trivial))
      (fun a => earlier X.code a (by trivial))
    exact Plan.decode X.layout.stamp _ e (step c r.solves e p fun t => (l.not_gt t).elim)
  have a : Runs X (D.bits B) := fun e w => step c r.solves e w fun _ => h
  exact ⟨a,fun e w => Plan.decode X.layout.stamp _ e (a e w),v,h⟩

theorem solve (M : Bare.Ground V) (g : Bare.Global M.toHeadData (k+2))
    {X : Input M.toHeadData R d u (k+1) b} {D : Clock X}
    (c : Correct X D f z) (mid : Middle X) :
    ∃ B : Tab M.toHeadData (k+1), Run (rules M.toHeadData f (k+1)) z B ∧
      Runs X (D.bits B) ∧ X.Prefix (D.rows B) ∧
      ∃ w, X.Done w ∧ ∀ e, before X.code 0 e → w e = D.rows B e := by
  obtain ⟨B,r,_⟩ := finite_blocks M g (rules _ f (k+1)) z
  obtain ⟨p,h⟩ := start c mid r
  exact ⟨B,r,p,h,X.completeRun h⟩
end
end R5ZHZYCore
