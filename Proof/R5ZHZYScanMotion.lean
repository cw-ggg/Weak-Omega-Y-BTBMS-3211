import R5ZHZYScanActual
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
variable (X : Input H R d u m b) {W : X.E → Row H}

/-- 只查首切实际取到的记录。 -/
structure Columns (W : X.E → Row H) : Prop where
  physical : ∀ x, (W X.startCut).take x → R5WPrices.Physical R decoder H x
  row : ∀ x, (W X.startCut).take x → ∀ z f, Load R H x z f → R5WKeys.Row R decoder H x z

variable (v : X.Done W) (w : X.Columns W)

def retained (W : X.E → Row H) (e : X.E) : Fibre H X.K (O H) :=
  { X.T W e with member := fun x => (X.T W e).member x ∧ (W X.startCut).take x }

include v in
theorem loaded (x) (p : (W X.startCut).take x) :
    ∃ z f, Load R H x z f ∧ X.cursor X.startCut x = R5WFreeze.start R z := by
  have live := Plan.present v.run p
  obtain ⟨_,_,_,c⟩ := live.1.1 rfl
  obtain ⟨_,_,_,st,l,_⟩ := R5WCrossStep.Child.read R c
  exact ⟨_,_,l,X.initial _ _ _ l _ st.2⟩

include w in
theorem reading (x) (p : (W X.startCut).take x) :
    R5WPrices.Reads R decoder (R5WPrices.col R H x) (X.P.height x) (R5WKeys.lengthAt R H x) :=
  R5WPrices.read X.sound X.complete (w.physical _ p).ordered (w.physical _ p).logged

open R5WKeys in
def panel (v : X.Done W) (w : X.Columns W) :
    Times.Panel R X.layout X.rising (X.retained W) X.A X.B where
  names := X.names
  cell := R5WKeys.cell R H X.P.height
  body := X.P.body
  live _ x _ i l := (R5WKeys.live ..).mpr (l.trans_le (X.bound x))
  order _ x h i l hi := by
    unfold R5WKeys.cell
    rw [if_pos (hi.trans_le (X.bound x))]
    split
    · rename_i t
      obtain ⟨z,f,ld,eq⟩ := X.loaded v x h.2
      have a := X.reading w x h.2
      rw [lengthAt,R5WPrices.col,address_eq R ld] at a
      rw [lengthAt,address_eq R ld] at t
      exact WithBot.coe_le_coe.mpr (row_order ld (w.row _ h.2 _ _ ld)
        (w.physical _ h.2).ordered a (eq ▸ l) t)
    exact bot_le
  name t x h := by
    apply R5WKeys.label_at
    intro l
    obtain ⟨z,f,ld,eq⟩ := X.loaded v x h.2
    rw [lengthAt,address_eq R ld] at l
    have e : X.cursor X.startCut x ≤ X.cursor t x := le_of_not_gt fun b => by
      have k := (num_order X.names _ _ R.less).mpr b
      have mono := X.layout.mono X.rising x (bottom _ t)
      letI := numOrder H
      exact mono.not_gt k
    obtain ⟨a,q,_⟩ := logged ld (w.row _ h.2 _ _ ld) (eq ▸ e) l
    exact ⟨a,q⟩
  key _ _ _ _ _ := X.read.compare ..

open Classical in
def prices (v : X.Done W) (w : X.Columns W) (e : X.E) : Times.Prices (X.panel v w) e := by
  have zero := R5WPrices.zero_at X.sound X.complete X.names X.checked X.alphabet
  refine X.rate.prices _ e (D := decoder) (f := X.P.height)
    (fun x l => (X.reading w x l.2).short (X.bound x)) ?_
    (fun _ _ _ _ s => R5WKeys.second R X.P.height s) ?_ (fun _ => rfl)
  · intro x _ i g
    have p := (stop_at R X.names x).choose_spec.2 _ ((R5WKeys.num_order X.names _ _ R.less).mpr g)
    exact (zero x i).1 p.2
  intro x l q h
  change R5WKeys.cell R H X.P.height x (X.Y.len x) = ↑q at h
  have t := (R5WKeys.live R X.P.height x (X.Y.len x) (H := H)).mp (h.symm ▸ WithBot.coe_ne_bot)
  have eq : X.Y.len x = clear R X.names x := by
    by_cases a : X.mid x
    · exact (t.ne (if_pos a)).elim
    exact if_neg a
  refine ⟨le_of_not_gt (fun lt => t.ne (X.full v lt l.1)),?_⟩
  rw [R5WKeys.second R X.P.height h]
  apply (zero _ _).2
  rw [eq] at t ⊢
  exact fun p => (stop_at R X.names x).choose_spec.1 ⟨t,p⟩

theorem restrict {i e : X.E} (adj : Adjacent i e) (x) (mx : (X.T W e).member x) :
    (X.retained W e).member x := ⟨mx,mx.1.2 _ ((bottom _ i).trans_lt adj.1)⟩

include v w in
theorem change (i e : X.E) (adj : Adjacent i e) (a : Label H) :
    Change (X.T W i) (X.T W e) a := by
  have law := (X.panel v w).motion adj (fun _ m =>
    ⟨Plan.present v.run (m.1.1.2 i adj.1),m.2⟩) (X.prices v w e) a
  have sub := X.restrict (W := W) adj
  exact ⟨fun x m => law.weak x (sub _ m),fun x y m t => law.strict x y (sub _ m) (sub _ t),
    fun x y m t => law.first x y (sub _ m) (sub _ t)⟩
end Input
end
end R5ZHZYScan
