import R5ZHZYClockNarrow
import R5ZHZYLayout
/-! 读取真实布局的积坐标。尾戳严格在积外。 -/
set_option autoImplicit false
set_option maxHeartbeats 5400000
namespace R5ZHZYClock
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock BoundedDef HullTriangle R5WDescent R5ZHZYScan R5ZHZYScan.Times
open R5ZHZYCore (Clock Schedule col move compress)
open R5ZHZYLayout (Grid Pos place)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k b : ℕ}

/-- 积外只指定任意默认值，其读法仍须拒绝这些位置。 -/
def position (t : Time H (k+1) b) : Pos H (k+2) :=
  Sum.elim place (fun _ => toLex (0,zero H)) (ofLex t)

theorem pos_inj (G : Grid H (k+2)) : Injective G.atPos := by
  intro x y h
  rcases lt_trichotomy x y with l|l|l
  · have p := (G.lt _ _).mpr l
    rw [h] at p
    exact (irreflexive H _ p).elim
  · exact l
  have p := (G.lt _ _).mpr l
  rw [h] at p
  exact (irreflexive H _ p).elim

variable [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d : Num V → Num V} {u : Num V → Old V} {X : Input H R d u (k+1) b}
  (G : Grid H (k+2)) (stamp : ∀ e : X.E, X.layout.events.code e = G.stamp e.val)

include stamp in
theorem position_iff (e : X.E) (i : Fin (k+2)) (x : O H) :
    G.atPos (toLex (i,x)) = X.layout.events.code e ↔ before X.code 0 e ∧
      (ofLex (position e.val)).1 = i ∧ (ofLex (position e.val)).2 = x := by
  rw [stamp]
  unfold before position R5ZHZYLayout.Grid.stamp
  generalize ofLex e.val = p
  cases p with
  | inl p =>
    simp only [Sum.elim_inl,comp_apply,true_and,(pos_inj G).eq_iff]
    rw [eq_comm,← ofLex.injective.eq_iff,ofLex_toLex,Prod.ext_iff]
  | inr i' =>
    refine iff_of_false (fun l => ?_) (fun h => Nat.not_lt_zero _ h.1)
    have a := G.above (toLex (i,x)) i'.val
    rw [l] at a
    exact irreflexive H _ a

def schedule : Schedule H X.layout.events (before X.code 0) (k+2) where
  block e := (ofLex (position e.val)).1
  tick e := (ofLex (position e.val)).2
  lt := by
    intro t e a b h
    have r (u : X.E) (p : before X.code 0 u) := (position_iff G stamp u _ _).mpr ⟨p,rfl,rfl⟩
    exact (G.lt _ _).mp (by rw [r t a,r e b];exact (X.layout.stamp _ _).mpr h)
  read := fun i e x u v => (G.test i x _ v u).congr fun y => position_iff G stamp (e y) i (x y)

abbrev gap (H : HeadData V) := HeadClock.next H (R5WClock.side (HeadClock.omega H) false)
include stamp in
theorem early (e : X.E) (a : before X.code 0 e) (r : (schedule G stamp).block e = 0) :
    (schedule G stamp).tick e < gap H := by
  have l : e < middle X.code := by
    apply (X.layout.stamp _ _).mp
    rw [← (position_iff G stamp e _ _).mpr ⟨a,r,rfl⟩,stamp]
    exact (G.lt _ _).mpr (Prod.Lex.left _ _ (Fin.succ_pos (0 : Fin (k+1))))
  rcases cases_cut X.code e with rfl|⟨i,h,s,rfl⟩|rfl|⟨x,s,rfl⟩|rfl
  · exact (zero_le H _).trans_lt (lt_next H _)
  · exact R5WClock.next_strict H (R5WClock.side_lt (.inl (num_lt_omega H i)))
  · exact l.false.elim
  · exact (l.asymm (low_paid ..)).elim
  exact (l.asymm (ml _)).elim

def basic : Clock X := compress (schedule G stamp) (gap H) (early G stamp)

variable {M : Bare.Ground V}

/-- 保留首块中每个实际地址及全部实切的价块号。 -/
structure Ready (X : Input M.toHeadData R d u (k+1) b) where
  clock : Clock X
  support : R5ZHZYPanel.Narrow clock → Support clock
  block : ∀ e, clock.block e = col (ofLex (position e.val)).1
  tick : ∀ e, e ≤ middle X.code → clock.tick e =
    move (gap M.toHeadData) (ofLex (position e.val)).1 (ofLex (position e.val)).2

variable {Y : Input M.toHeadData R d u (k+1) b}

def ready (G : Grid M.toHeadData (k+2)) (a : ∀ e : Y.E, Y.layout.events.code e = G.stamp e.val) :
    Ready Y :=
  let p := normalize (basic G a)
  ⟨p.choose,p.choose_spec.2.2,fun e => congrFun p.choose_spec.1 e,p.choose_spec.2.1⟩

namespace Ready
variable {X : Input M.toHeadData R d u (k+1) b} (w : Ready X)

theorem finish (z : Old V) : R5ZHZYPanel.Finish w.clock z :=
  R5ZHZYPanel.finish_old w.support

theorem first_name : w.clock.name X.startCut = R5ZHZYCore.address (0 : Fin (k+1)) (zero M.toHeadData) := by
  unfold R5ZHZYCore.Schedule.name
  rw [w.block,w.tick _ (fm _).le]
  rfl

theorem bare_name (i h s) : w.clock.name (bare X.code i h s) = R5ZHZYCore.address (0 : Fin (k+1))
    (HeadClock.next M.toHeadData (R5WClock.side (HeadClock.cast M.toHeadData i) s)) := by
  unfold R5ZHZYCore.Schedule.name
  rw [w.block,w.tick _ (high_bare ..).le]
  rfl

theorem mid_name : w.clock.name (middle X.code) =
    R5ZHZYCore.address (0 : Fin (k+1)) (HeadClock.add M.toHeadData (gap M.toHeadData) (zero M.toHeadData)) := by
  unfold R5ZHZYCore.Schedule.name
  rw [w.block,w.tick _ le_rfl]
  rfl

theorem price_block (x : X.Y.Occ) (s : Bool) (i : Fin (k+1)) (q : O M.toHeadData)
    (h : X.code x = toLex (.inl (toLex (i,q)))) : w.clock.block (paid X.code x s) = i := by
  rw [w.block]
  change col (ofLex (position (bill (X.code x) s))).1 = i
  rw [h]
  rfl
end Ready
end
end R5ZHZYClock
