import R5ZHZYScanMotion
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WFreeze R5WBranches R5ZHZYCover R5ZHZYScan.Times
noncomputable section
variable {U I : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {m b : ℕ} {d : Num V → Num V} {u : Num V → Old V}
  [LinearOrder I] {key : Old V → I} {r : Ranking H}
namespace Input
open R5WHistory (Answer Parent CheckRow Reaches Listed Inspect reply)
open R5WChanges (Ledger query OnRoute Full follow)
variable (X : Input H R d u m b) {W : X.E → Row H}

/-- 指定一次跨越的实物查询和逐个回复的比较。
    对齐只看新池成员，不预设谁会在新切选中。 -/
structure Route (W : X.E → Row H) (e : X.E) (x : Old V) (a : O H) where
  j : Num V
  stack : Num V
  base : Num V
  t : Num V
  k : Num V
  start : Num V
  y : Num V
  seen : Listed R (d j) base stack
  index : t < len R stack
  above : base ≤ t
  prior : Parent R (get R stack t) k start
  current : Answer R (get R stack t) (R.S k) y
  book : Ledger R H
  source : R.S start ∈ book.used
  target : y ∈ book.used
  old : book.name (R.S start) = ↑a
  now : book.name y = (X.T W e).name x
  align : ∀ i z, i < t → book.rel i z → (X.T W e).member z →
    let p := reply R (query R stack t k) i
    p ∈ book.used ∧ book.name p = (X.T W e).name z ∧ ∀ j, p = R.S j → j < i
  strict : ∀ i z, OnRoute R (query R stack t k) t start y i → book.rel i z →
    (X.T W e).member z → reply R (query R stack t k) i = y →
    (X.T W e).key x < (X.T W e).key z ∧ (X.T W e).size x < (X.T W e).size z

variable (v : X.Done W) {e : X.E} {x : Old V} {a : O H}
include v

theorem find (t : X.Route W e x a) (check : Full R (d t.j))
    (k : (W e).keep a) (drop : (X.T W e).name x < ↑a) :
    let P := X.plan
    letI := numOrder H
    letI := numBot (H := H) P.h
    ∀ b, (P.T W e).leastBad P.D b → b ≤ (P.T W e).name x →
      ∃ z, (W e).take z ∧ (P.T W e).name z = (P.T W e).name x ∧
        (P.T W e).key x < (P.T W e).key z ∧ (P.T W e).size x < (P.T W e).size z := by
  intro P b low le
  let ask := query R t.stack t.t t.k
  have c := check.atRow t.seen t.index t.prior
  have row := (((X.src.inspect t.j).layer t.seen).2 _ t.index t.above).1
  have init := R5WChanges.start c row t.prior t.current (fun h =>
    drop.ne (t.now.symm.trans ((congrArg t.book.name h).trans t.old)))
  obtain ⟨r,atM,ticket⟩ := t.book.ticket _ _ ((Plan.request v.run _ _).mp k).1 t.source t.old
  have pick : Def V (up {nat} old) (fun z : Num V × Old V => (W e).take z.2) :=
    (v.visible.atCut e).comp Prod.snd (by rintro _ rfl;exact Term.snd _ _)
  obtain ⟨i,⟨w,z,h,p⟩,minimal⟩ := leastNum H
    ((R5WChanges.route_def R X.names ask t.t t.start t.y).and ((t.book.read.and pick).ex (olds H)))
    ⟨t.start,init,r,atM,(Plan.enrolled v.run k ticket).1⟩
  have live := Plan.present v.run p
  obtain ⟨used,eq,smaller⟩ := t.align i z w.1 h live
  by_cases hit : reply R ask i = t.y
  · exact ⟨z,p,eq.symm.trans ((congrArg t.book.name hit).trans t.now),t.strict i z w h live hit⟩
  obtain ⟨j,l,step,next⟩ := follow c init.1 w smaller hit
  have lt : t.y < R.S j := by
    rcases R.cases_num t.y with zero|⟨q,f⟩
    · rw [zero,R.z,R.s,R.M.lt_next_iff]; exact R.M.zero _
    rw [f,R.s,R.M.lt_next_iff,R.M.next]
    exact (next.2.2 q f).1
  have useJ : R.S j ∈ t.book.used := step ▸ used
  have high : b < (X.T W e).name z := le.trans_lt (t.now ▸
    (t.book.strict t.target used (lt.trans_eq step.symm)).trans_eq eq)
  obtain ⟨o,name,keep⟩ := Plan.higher v.run p b low high
  obtain ⟨s,along,hq⟩ := t.book.ticket j o ((Plan.request v.run _ _).mp keep).1 useJ
    ((congrArg t.book.name step.symm).trans (eq.trans name))
  exact (minimal j ((R5WKeys.num_order X.names _ _ R.less).mpr l)
    ⟨next,s,along,(Plan.enrolled v.run keep hq).1⟩).elim

omit v in
theorem full_check {t : Num V → Num V} (book : R5WHistory.Book R H decoder tests d t) (i) : Full R (d i) :=
  (book.finalCheck i).2.2.2.2.2.2.2.2.1

end Input
end
end R5ZHZYScan
