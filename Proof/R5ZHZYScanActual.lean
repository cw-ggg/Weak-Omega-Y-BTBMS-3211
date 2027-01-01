import R5ZHZYScanPrice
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
open Classical in
def trim (B : R5WChart.Rows H) (P : Old V → Prop) (t : Def V {old} P) : R5WChart.Rows H where
  len x := if P x then B.len x else B.clear x
  clear := B.clear
  le x := by
    letI := numOrder H
    split
    · exact B.le _
    exact le_rfl
  lengths := by
    have flag := t.fst (nat (V := V))
    apply ((flag.and B.lengths).or (flag.neg.and B.counts)).congr
    intro z
    by_cases h : P z.1 <;> simp [h]
  counts := B.counts

structure Input (H : HeadData V) (R : RawModel (Tests V)) (d : Num V → Num V)
    (u : Num V → Old V) (m b : ℕ) where
  names : BareRun.Named H
  h : let A := R.toRaw; letI := numOrder H; KeyDecode.Numbers A
  D : letI := numOrder H; letI := numBot (H := H) h; Tails (Num V) (Old V)
  adm : letI := numOrder H; letI := numBot (H := H) h; D.admissible = Admissible H
  src : R5WBranches.Source R decoder d
  checked : R5WKeys.Checked R decoder
  sound : R5WPrices.Sound R decoder
  ad : Admissible H u
  mem : ∀ i, R5WBlocks.member H R d (u i)
  A : Type
  B : Type
  C : Type
  K : Type
  [oA : LinearOrder A]
  [oB : LinearOrder B]
  [oC : LinearOrder C]
  [oK : LinearOrder K]
  ord : R5WKeys.TextOrder R H A
  P : R5WKeys.Parts H A B
  k : Keys V K
  p : Ranking H
  alphabet : R5WPrices.Trim ord (R5WPrices.pureZero sound names) C
  complete : R5WKeys.Complete R ord P
  read : R5WKeys.Reads R P k
  mid : Old V → Prop
  midDef : Def V {old} mid
  audit : R5WPrices.Audit R decoder P alphabet.alpha (trim (rows R names) mid midDef)
  quota : Price.Quota (R := R) (Y := trim (rows R names) mid midDef) (F := alphabet.alpha) (P := P) m b
  pi : (Num V → WithBot C) → O H
  low : Price.Low audit quota pi
  layout : Layout (Price.index audit quota pi)

attribute [instance] Input.oA Input.oB Input.oC Input.oK
namespace Input
variable (X : Input H R d u m b)

abbrev Y := trim (rows R X.names) X.mid X.midDef
abbrev code := Price.index X.audit X.quota X.pi
abbrev E := Times.Cut X.code
abbrev startCut := first X.code
abbrev terminal := last X.code
abbrev cost := R5WCrossSize.rank R X.names X.p

def rate : Rate R X.code (X.alphabet.alpha.cap 0) where
  full := X.audit.full
  positive := X.audit.positive
  compare x y := (Price.compare X.audit X.quota X.pi X.low x y).1
  same x y := (Price.compare X.audit X.quota X.pi X.low x y).2

theorem rising : Rising X.code := by
  rintro ⟨⟨v,i⟩,h⟩ ⟨⟨w,j⟩,g⟩ e l
  change v = w at e
  subst w
  have t : i < j := (R5WKeys.num_order X.names _ _ R.less).mp l
  have z : R.S i < R.S j := (R5WBlocks.lt_next R).mpr ((R5WBlocks.next R).mpr t)
  exact (X.rate.compare ..).mpr ((X.audit.read ⟨(v,j),g⟩).rise z)

abbrev cursor := X.layout.cut X.rising

def plan : Plan H R.toRaw X.E X.K (O H) where
  h := X.h
  D := X.D
  p := X.cost
  slots := slots R X.names
  first := X.startCut
  bottom := bottom X.code
  raw := (R5WCrossStep.origin R X.names X.ad).raw
    (fun e x => R5WFreeze.label R H x (X.cursor e x))
    (fun e x => X.k.value x (X.cursor e x)) (fun _ => X.cost.size)


theorem data : TableData X.layout.events X.plan.raw := by
  let C := X.layout.events
  have r0 := X.layout.read X.rising
  have t : Term {C.code} C.code := .inl rfl
  unfold plan
  dsimp only
  apply R5WRegister.Origin.data
  · refine (r0.fst mark).bind (numbers H) (S := fun z => R5WChoose.tag
      (label R H z.1.1.2 z.2) = z.1.2) ?_
    exact label_def R X.names (u := fun z : ((X.E × Old V) × O H) × Num V => z.1.1.2) (t := Prod.snd) (d := fun z : ((X.E × Old V) × O H) × Num V => z.1.2)
      (((Term.snd _ _).fst _).fst _) (Term.snd _ _) ((Term.snd _ _).fst _)
  let Δ := up (up {C.code} (old (V := V))) (old (V := V))
  have r : Calc H Δ (fun z => X.cursor z.1.1 z.2) := by
    apply r0.comp (fun z : (X.E × Old V) × Old V => (z.1.1,z.2))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact Term.snd _ _
    obtain rfl : j = C.code := hj
    exact (t.fst _).fst _
  refine (r0.fst old).bind (numbers H) (S := fun z => X.k.value z.1.1.2 z.2 <
    X.k.value z.1.2 (X.cursor z.1.1.1 z.1.2)) ?_
  refine (r.fst nat).bind (numbers H) (S := fun z => X.k.value z.1.1.1.2 z.1.2 <
    X.k.value z.1.1.2 z.2) ?_
  apply X.k.less.comp (fun z : (((X.E × Old V) × Old V) × Num V) × Num V => (((z.1.1.1.2,z.1.2),z.1.1.2),z.2))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨_,rfl|⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩⟩,rfl⟩)
  · exact Term.snd _ _
  · exact ((Term.snd _ _).fst _).fst _
  · exact (Term.snd _ _).fst _
  obtain rfl : j = old := hj
  exact (((Term.snd _ _).fst _).fst _).fst _


theorem initial (x z g) (l : Load R H x z g) (j) (a : Reply R (head R z) j) :
    X.cursor X.startCut x = R5WFreeze.start R z :=
  (X.layout.first_cut X.rising x).trans (R5WFreeze.init R X.names l a)

variable (W : X.E → Row H)
abbrev T := X.plan.T W

theorem child {x v : Old V} {a : O H} (c : R5WCrossStep.Child R H a v x)
    (o : (R5WCrossStep.origin R X.names X.ad).source a v)
    (k : a = zero H ∨ (W X.startCut).keep a) :
    (X.T W X.startCut).member x ∧ (X.T W X.startCut).name x = ↑a := by
  have n : (X.plan.raw X.startCut).name x = ↑a := R5WCrossStep.first_label R c (X.initial x)
  refine ⟨⟨⟨fun _ => ⟨a,v,o,c⟩,fun t l => ((bottom _ t).not_gt l).elim⟩,fun _ => ?_⟩,n⟩
  exact k.elim (fun z => .inl (z ▸ n)) (fun p => .inr ⟨_,p,n⟩)

theorem posts : Posts R u (X.T W X.startCut) := by
  intro x t
  obtain ⟨i,c⟩ := R5WCrossStep.ticket R X.src X.mem t
  exact X.child W c (.inl ⟨rfl,i,rfl⟩) (.inl rfl)

theorem pair (x y) (tx : Ticket R H u (numeral H x)) (ty : Ticket R H u (numeral H y)) :
    (X.T W X.startCut).key (numeral H x) < (X.T W X.startCut).key (numeral H y) ↔
      R5WMixed.Before R decoder (loc R x) (loc R y) := by
  obtain ⟨a,g,i,l,q⟩ := R5WKeys.ticket_origin X.src X.mem tx
  obtain ⟨b,h,j,m,v⟩ := R5WKeys.ticket_origin X.src X.mem ty
  change X.k.value _ (X.cursor _ _) < X.k.value _ (X.cursor _ _) ↔ _
  rw [X.initial _ _ _ l _ q,X.initial _ _ _ m _ v]
  exact R5WKeys.mixed_iff X.checked a b X.complete X.read

def cuts : Cursors H (X.T W) := X.layout.cursors X.rising _ fun _ _ _ x _ eq =>
  ⟨congrArg (R5WFreeze.label R H x) eq,congrArg (X.k.value x) eq⟩

structure Done (W : X.E → Row H) : Prop where
  run : X.plan.Runs W
  visible : Plan.Visible X.layout.events W
  mid : (W (middle X.code)).take = X.mid

variable {W} (v : X.Done W)

open Classical in
theorem bound (x : Old V) : X.Y.len x ≤ R5WKeys.lengthAt R H x := by
  change (if X.mid x then (rows R X.names).len x else (rows R X.names).clear x) ≤ _
  split
  · exact le_rfl
  apply le_of_not_gt
  intro e
  have w := (R5WKeys.num_order X.names _ _ R.less).mpr e
  have le := (rows R X.names).le x
  letI := numOrder H
  exact le.not_gt w

include v

theorem full {e : X.E} {x : Old V} (l : middle X.code < e) (mx : (X.T W e).member x) :
    X.Y.len x = R5WKeys.lengthAt R H x := by
  have p := mx.1.2 _ l
  rw [v.mid] at p
  exact if_pos p

theorem exhausted {x : Old V} (p : (W X.terminal).take x) :
    X.cursor X.terminal x = R5WKeys.lengthAt R H x :=
  (X.layout.finish X.rising _).trans (X.full v (ml _) (Plan.present v.run p))

theorem spent {x : Old V} (p : (W X.terminal).take x) : (X.T W X.terminal).name x = ⊥ := by
  apply R5WFreeze.last_label R (k := X.cursor X.terminal x)
  intro z g l
  rw [X.exhausted v p,R5WKeys.lengthAt,address_eq R l]

end Input
end
end R5ZHZYScan
