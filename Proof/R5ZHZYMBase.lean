import R5ZHZYFront
import R5ZHZYCore
import R5ZHZYLayoutStamp
/-! 空付费域上的实际扫描。这里只使用到中切为止的行方程。 -/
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

/-- 占位只用来将所有列截到 clear，实际中切稍后求出。 -/
def vacant : Front M R k := ⟨X,⟨fun _ => False,Def.constProp M.toHeadData.height False,
  fun _ h => h.elim,fun _ => ⟨obj H₀ (zero H₀),fun x _ => iff_false_intro (HeadClock.empty H₀ x)⟩⟩⟩

theorem none (x : (vacant X).rows.Occ) : False := ((vacant X).trim_eq _ _ |>.mp x.property).1

theorem noQuota : Price.Quota (R := R) (Y := (vacant X).rows) (F := X.trim.alpha) (P := X.P) (k+1) 0 :=
  fun x => (none X x).elim

abbrev code := Price.index (vacant X).audit (noQuota X) (fun _ => zero H₀)

def grid := Classical.choice (R5ZHZYLayout.grid X.gl)

def chart : Chart (code X) where
  stamp := (grid X).stamp
  bound := (grid X).tail (2*(0+1)+1)
  inside e := (grid X).bounded_stamp e.val
  lt e f := (grid X).order e.val f.val
  empty side _ _ t d := (grid X).side_read 0 side t d
  paid := by
    intro Y Δ s x y _ _
    exact (Def.constProp M.toHeadData.height False).congr fun i => (none X (x i)).elim

def blank : Input H₀ R X.d X.u (k+1) 0 :=
  ⟨X.names,X.pre.h,X.pre.D,X.pre.adm,X.src,X.b,X.sound,X.ad,X.pool,
    X.A,X.B,X.C,X.K,X.ord,X.P,X.k,X.p,X.trim,X.top,X.read,(vacant X).mid.chosen,
    (vacant X).mid.read,(vacant X).audit,noQuota X,fun _ => zero H₀,
    fun x => (none X x).elim,(chart X).layout⟩

theorem start : beginning (blank X) = X.pre := by
  change (⟨X.pre.h,X.pre.D,X.pre.adm,R5WCrossSize.rank R X.names X.p⟩ : Start R X.names X.ad X.k) = _
  rw [← X.costEq]

theorem range (e : (blank X).E) : before (blank X).code 0 e ↔ e ≤ middle (blank X).code := by
  rcases cases_cut _ e with rfl|⟨i,h,s,rfl⟩|rfl|⟨x,s,rfl⟩|rfl
  · exact iff_of_true trivial (fm _).le
  · exact iff_of_true trivial (high_bare ..).le
  · exact iff_of_true trivial le_rfl
  · exact (none X x).elim
  exact iff_of_false (Nat.not_lt_zero _) (not_le.mpr (ml _))

/-- 此时每个积内实切都是前段切。 -/
def rectangle : Grid H₀ (blank X).layout.events (before (blank X).code 0) k where
  point j q := (grid X).atPos (toLex (j,q))
  order _ _ _ _ := (grid X).lt _ _
  test := (grid X).test
  inside := by
    intro e
    rcases cases_cut _ e with rfl|⟨i,h,s,rfl⟩|rfl|⟨x,s,rfl⟩|rfl
    · exact iff_of_true trivial ⟨0,zero H₀,rfl⟩
    · exact iff_of_true trivial ⟨0,R5ZHZYLayout.point (toLex (HeadClock.cast H₀ i,s)),rfl⟩
    · exact iff_of_true trivial ⟨Fin.succ 0,zero H₀,rfl⟩
    · exact (none X x).elim
    refine iff_of_false (Nat.not_lt_zero _) ?_
    rintro ⟨j,q,r⟩
    have l := (grid X).above (toLex (j,q)) (2*(0+1))
    rw [r] at l
    exact irreflexive H₀ _ l

def clock : Clock (blank X) := Classical.choice (front_bound (rectangle X) rfl (fun _ _ _ => rfl) rfl)

abbrev Raw (z : Old V) := RawData (clock X) z

end
end R5ZHZYM
