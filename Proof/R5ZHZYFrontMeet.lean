import R5ZHZYFrontPrice
import R5ZHZYTraceGround
/-! 把严格过去只在两个交谓词上的依赖明确分离出来。 -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace R5ZHZYFront
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5WLogic R5WFreeze R5ZHZYScan
noncomputable section
variable {U K E L : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder K] [LinearOrder E] [LinearOrder L] {A : Raw (Tests V)}

def past (W : E → Row H) (e : E) : Row H where
  keep a := ∀ u, u < e → (W u).keep a
  take x := ∀ u, u < e → (W u).take x

theorem equalNext (P : Plan H A E K (O H)) (Q : Plan H A L K (O H))
    (W : E → Row H) (Z : L → Row H) (e : E) (t : L) (prio : P.p = Q.p)
    (tails : P.D = Q.D) (slots : P.slots = Q.slots)
    (raw : P.raw e = Q.raw t) (initial : e = P.first ↔ t = Q.first)
    (agree : past W e = past Z t) : P.next W e = Q.next Z t := by
  have b : P.base W e = Q.base Z t := by
    dsimp only [Plan.base]
    rw [raw]
    congr 1
    funext x
    exact propext (and_congr (imp_congr initial Iff.rfl) (iff_of_eq (congrFun (congrArg Row.take agree) x)))
  have h : P.hit W e = Q.hit Z t := by
    unfold Plan.hit
    rw [b,prio,tails]
  have i : P.initial W e = Q.initial Z t := by
    funext x
    unfold Plan.initial
    rw [b,prio,tails]
    by_cases f : e = P.first
    · simp only [f,initial.mp f,if_true]
    simp only [f,mt initial.mpr f,if_false]
  have o : P.localOK W e = Q.localOK Z t := by
    funext a
    unfold Plan.localOK
    rw [raw,slots,h,i]
    exact propext (and_congr_right fun _ => and_congr_left' (iff_of_eq (congrFun (congrArg Row.keep agree) a)))
  unfold Plan.next Plan.flags Plan.depends
  rw [o,i,h]

theorem past_first (P : Plan H A E K (O H)) (W : E → Row H) :
    past W P.first = ⟨fun _ => True,fun _ => True⟩ := by
  refine congrArg₂ Row.mk (funext fun _ => ?_) (funext fun _ => ?_) <;>
    exact propext (iff_true_intro fun u l => ((P.bottom u).not_gt l).elim)

theorem earlier_of_next (P : Plan H A E K (O H)) (W : E → Row H) (e : E)
    (x : Old V) (q : (P.next W e).take x) : (past W e).take x := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  have h (a) (z : Occurs P.D P.p A (P.base W e) a x) : (past W e).take x := by
    obtain ⟨d,t,rfl⟩ := hit_bad P.h P.p _ _ _ P.D z
    exact (t.2.1 ⊥).1.2
  rcases q with ⟨a,_,t⟩|⟨a,_,t⟩ <;> exact h _ t

abbrev BareRows (H : HeadData V) := ∀ k, R5WChart.Longer H k → Bool → Row H

def collect (z : Row H) (w : BareRows H) : Row H where
  keep a := z.keep a ∧ ∀ k h s, (w k h s).keep a
  take x := z.take x ∧ ∀ k h s, (w k h s).take x

section
variable [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
namespace Start
variable (F : Start R names ad keys)

/-- 只在 true 处调用下一行。false 处的输入存初切与全部裸切的交。 -/
def atClear : Plan H R.toRaw Bool K (O H) where
  h := F.h
  D := F.D
  p := F.p
  slots := slots R names
  first := false
  bottom _ := bot_le
  raw := (R5WCrossStep.origin R names ad).raw
    (fun _ x => label R H x ((rows R names).clear x))
    (fun _ x => keys.value x ((rows R names).clear x)) (fun _ => F.p.size)

abbrev meet (w : BareRows H) := collect (F.W ()) w
abbrev middle (w : BareRows H) := F.atClear.next (fun _ => F.meet w) true

theorem earlier (w : BareRows H) (x : Old V) (p : (F.middle w).take x) : F.pick x :=
  (earlier_of_next F.atClear (fun _ => F.meet w) true x p false (by decide)).1

open R5ZHZYTrace (Rules Run Tab Expressed expressed_outer)
variable {r : ℕ} {T : Tab H r} {f : Rules r} {z : Old V}

def fromTrace (w : BareRows H) (run : Run f z T) (q : Expressed T (F.middle w).take) : Mid F.pick where
  chosen := (F.middle w).take
  read := expressed_outer run.readable q
  earlier := F.earlier w
  trace b := by
    obtain ⟨c,e⟩ := run.trace q b
    exact ⟨c,fun x t => (e x).trans (and_iff_right t)⟩
end Start
end

open R5ZHZYScan.Times R5ZHZYCover.Price.Shape
variable {Y : Type} {m b : ℕ} {c : Y → Block m b (O H)}

def readBare (c : Y → Block m b (O H)) (W : Cut c → Row H) : BareRows H :=
  fun k h s => W (bare c k h s)

theorem collect_iff (W : Cut c → Row H) (P : Row H → Prop) :
    (∀ t, t < middle c → P (W t)) ↔ P (W (first c)) ∧ ∀ k h s, P (readBare c W k h s) := by
  refine ⟨fun p => ⟨p _ (fm c),fun k h s => p _ (high_bare c k h s)⟩,?_⟩
  rintro ⟨a,b⟩ t l
  rcases cases_cut c t with rfl|⟨k,h,s,rfl⟩|rfl|⟨x,s,rfl⟩|rfl
  · exact a
  · exact b k h s
  · exact l.false.elim
  · exact (l.asymm (low_paid ..)).elim
  exact (l.asymm (ml c)).elim

theorem collect_eq (W : Cut c → Row H) : past W (middle c) = collect (W (first c)) (readBare c W) :=
  congrArg₂ Row.mk
    (funext fun a => propext (collect_iff W (fun r => r.keep a)))
    (funext fun x => propext (collect_iff W (fun r => r.take x)))

theorem past_const (v : Row H) : past (fun _ : Bool => v) true = v := by
  have e (p : Prop) : (∀ i : Bool, i < true → p) ↔ p :=
    ⟨fun k => k false (by decide),fun q _ _ => q⟩
  exact congrArg₂ Row.mk (funext fun a => propext (e (v.keep a))) (funext fun x => propext (e (v.take x)))
end
end R5ZHZYFront
