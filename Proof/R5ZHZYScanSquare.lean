import R5ZHZYScanBody
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark mark_inj)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {n : ℕ} {M : Bare.Ground V}

open R5WFreeze.Safe
theorem square (H : HeadData V) {P : Old V → Old V → Prop}
    (d : Def H (up {old} old) (fun z => P z.1 z.2)) : Square V P := by
  intro b
  obtain ⟨s,r⟩ := TestGraphs.product H.model b b
  have f : Def H {old} (fun z => ∃ x y, Graph.Pair (part V) z x y ∧ P x y) := by
    refine exOld _ ?_
    intro Y Δ π t x u
    refine exOld _ ?_
    intro Z Θ ρ w y l
    refine (pair_old_def (z := π ∘ ρ) ((t.trans w).term (.inl rfl)) (w.term u) l).and ?_
    apply d.comp (fun z => (x (ρ z),y z))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact l
    obtain rfl : j = old := hj
    exact w.term u
  obtain ⟨g,read⟩ := slice f s
  refine ⟨g,fun x y hx hy => ?_⟩
  have inS (z) (p : Graph.Pair (part V) z x y) := (r z).mpr ⟨_,hx,_,hy,p⟩
  constructor
  · rintro ⟨z,m,p⟩
    obtain ⟨u,v,q,h⟩ := (read z (inS z p)).mp m
    obtain ⟨rfl,rfl⟩ := p.injective q
    exact h
  intro h
  obtain ⟨z,p⟩ := Image.pair H.model x y
  exact ⟨z,(read z (inS z p)).mpr ⟨x,y,p,h⟩,p⟩

theorem catalogue (M : Bare.Ground V) :
    ∃ p : Ranking M.toHeadData, Eval M.toHeadData {old} mark p.code := by
  let H := M.toHeadData
  have catalog (r : Old V) : Def H {mark} (fun a => HullCatalog.Value H a r) :=
    value_def (i := id) (z := fun _ => r) (.inl rfl) (Term.const H (.old r.property))
  choose c good low using fun r => HullTriangle.least_ord (catalog r).forget (HullCatalog.all_covered H M.vl r)
  have inj : Injective c := by
    intro x y e
    exact HullCatalog.value_unique (good x) (e.symm ▸ good y)
  let Γ := up {old (V := V)} (mark (H := H))
  have t : Term H {old} (old (V := V)) := .inl rfl
  have u : Def H Γ (fun z => HullCatalog.Value H z.2 z.1) :=
    value_def (Term.snd H _ _) (t.fst _)
  have q : Def H Γ (fun z => ∀ a, a < z.2 → ¬ HullCatalog.Value H a z.1) := by
    refine allOrd ?_
    intro Y Δ π m a w
    exact (lt_mark (x := a) (y := fun y => (π y).2) w (m.term (Term.snd H _ _))).imp
      (value_def (i := a) (z := fun y => (π y).1) w (m.term (t.fst _))).neg
  have d : Def H Γ (fun z => c z.1 = z.2) := by
    refine (u.and q).congr ?_
    rintro ⟨r,a⟩
    dsimp only
    exact ⟨fun ⟨v,l⟩ => le_antisymm (le_of_not_gt fun lt => low r a lt v)
      (le_of_not_gt fun lt => l _ lt (good r)),by rintro rfl; exact ⟨good r,low r⟩⟩
  exact ⟨⟨c,c,d.forget,d.forget,inj⟩,d⟩

open R5WCrossSize
variable [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
theorem priority (M : Bare.Ground V) (names : BareRun.Named M.toHeadData) :
    ∃ p : Ranking M.toHeadData,
      Square V (fun x y => (rank R names p).rank x ≤ (rank R names p).rank y) := by
  obtain ⟨p,s⟩ := catalogue M
  refine ⟨p,square M.toHeadData ?_⟩
  have d := R5WFreeze.Safe.compare (R5WCrossSize.cost R names)
  have a := R5WFreeze.Safe.converse (P := fun x y => (rank R names p).size x < (rank R names p).size y) d
  have b := R5WFreeze.Safe.converse (P := fun x y => p.code x < p.code y) (R5WFreeze.Safe.compare s)
  refine (d.or ((d.neg.and a.neg).and b.neg)).congr ?_
  intro z
  rw [Ranking.rank,Ranking.rank,Prod.Lex.le_iff,ofLex_toLex,ofLex_toLex]
  change _ ↔ _ ∨ _ ∧ p.code z.1 ≤ p.code z.2
  simp only [not_lt]
  exact or_congr Iff.rfl (and_congr ⟨fun v => le_antisymm v.2 v.1,fun v => ⟨v.ge,v.le⟩⟩ Iff.rfl)

namespace Input
variable {R} {m b : ℕ} {d : Num V → Num V} {u : Num V → Old V}
  (X : Input H R d u m b) (W : X.E → Row H)

theorem firstEdge (a : Label H) (live : ∃ x, (X.T W X.startCut).member x ∧
    (X.T W X.startCut).name x = a) : Square V (Edge (X.T W X.startCut) a) := by
  obtain ⟨x,m,rfl⟩ := live
  let a := (X.T W X.startCut).name x
  have localEdge : Square V (Edge (X.plan.raw X.startCut) a) := by
    have z := (R5WCrossStep.Safe.stock R X.names X.ad).and (R5WFreeze.Safe.name R X.names X.localFirst a)
    apply square H
    exact (z.comp Prod.snd (by rintro _ rfl;exact Term.snd H _ _)).and
      (R5WFreeze.Safe.key (R5WKeys.localKey X.names X.read) X.localFirst)
  have same : Edge (X.T W X.startCut) a = Edge (X.plan.raw X.startCut) a := by
    funext y z
    apply propext
    refine and_congr_left' (and_congr_left fun h => ?_)
    constructor
    · exact fun s => s.1.1 rfl
    intro t
    refine ⟨⟨fun _ => t,fun e l => ((Times.bottom _ e).not_gt l).elim⟩,fun _ => ?_⟩
    have eq : (X.plan.raw X.startCut).name z = (X.plan.raw X.startCut).name x := h
    rw [eq]
    exact m.2 rfl
  exact same.symm ▸ localEdge

theorem laterEdge {e : X.E} (later : X.startCut < e) (a : Label H)
    (cut : Calc H {old} (X.cursor e))
    (window : ∀ b : Old V, ∃ s : Old V, ∀ y, Mem (part V) y b → (X.T W e).name y = a →
      (Mem (part V) y s ↔ ∀ t, t < e → (W t).take y)) : Square V (Edge (X.T W e) a) := by
  have raw : Square V (fun x y => (X.T W e).name y = a ∧ (X.T W e).key y < (X.T W e).key x) := by
    apply square H
    exact ((R5WFreeze.Safe.name R X.names cut a).comp Prod.snd (by rintro _ rfl; exact Term.snd H _ _)).and
      (R5WFreeze.Safe.key (R5WKeys.localKey X.names X.read) cut)
  intro b
  obtain ⟨s,r⟩ := window b
  obtain ⟨k,l⟩ := raw b
  obtain ⟨f,h⟩ := restrictTarget H k s
  refine ⟨f,fun x y mx my => ?_⟩
  have inter : (X.T W e).member y ↔ ∀ t, t < e → (W t).take y := Plan.inter e ⟨⟨_,later⟩⟩ y
  rw [h,l _ _ mx my,Edge,inter]
  dsimp only
  by_cases eq : (X.T W e).name y = a
  · rw [r y my eq]
    tauto
  tauto
end Input
end
end R5ZHZYScan
