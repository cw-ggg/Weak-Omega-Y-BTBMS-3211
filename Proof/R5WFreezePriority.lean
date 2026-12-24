import R5WFreezeCatalog
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WFreeze.Safe
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark mark_inj)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {n : ℕ} {M : Thin.Model true (n+1) V}

theorem slice {P : Old V → Prop} (d : Def H {old} P) (b : Old V) : Window b P := by
  obtain ⟨q,m,e,t,v⟩ := d
  have k : Bare.Endpoint.Inside.Def (part V) {id} P := by
    refine (Bare.Endpoint.Inside.matrix (H := H) (Γ := {id}) m
      (σ := fun x i => e i x) ?_).congr fun z => v z
    intro i
    rcases t i with h|⟨x,l,t⟩
    · rw [show e i = old from h]
      exact .inl ⟨id,.inl rfl,rfl⟩
    simp only [t]
    exact Bare.Endpoint.Inside.Known.const _ l
  obtain ⟨c,u⟩ := k.separate H.model b
  exact ⟨c,fun x a => (u x).trans (and_iff_right a)⟩

theorem square {P : Old V → Old V → Prop}
    (d : Def M.toHeadData (up {old} old) (fun z => P z.1 z.2)) : OnSquares M P := by
  apply of_old
  intro b
  obtain ⟨s,r⟩ := TestGraphs.product M.model b b
  have f : Def M.toHeadData {old} (fun z => ∃ x y, Graph.Pair (part V) z x y ∧ P x y) := by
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
  obtain ⟨z,p⟩ := Image.pair M.model x y
  exact ⟨z,(read z (inS z p)).mpr ⟨x,y,p,h⟩,p⟩

theorem catalogue (M : Thin.Model true (n+1) V) :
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

theorem compare {f : Old V → O H} (d : Eval H {old} mark f) :
    Def H (up {old} old) (fun z => f z.1 < f z.2) := by
  let Γ := up {old (V := V)} (old (V := V))
  have r : Eval H Γ mark (f ∘ Prod.snd) := d.comp Prod.snd (by rintro _ rfl;exact Term.snd H _ _)
  refine (d.fst old).bind (marks H) (S := fun z => z.2 < f z.1.2) ?_
  refine (r.fst mark).bind (marks H) (S := fun z => z.1.2 < z.2) ?_
  exact lt_mark (x := fun z : ((Old V × Old V) × O H) × O H => z.1.2) (y := Prod.snd)
    ((Term.snd H _ _).fst _) (Term.snd H _ _)

theorem converse {P : Old V → Old V → Prop} (d : Def H (up {old} old) (fun z => P z.1 z.2)) :
    Def H (up {old} old) (fun z => P z.2 z.1) := by
  apply d.comp Prod.swap
  rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
  · exact (show Term H {old} (old (V := V)) from .inl rfl).fst _
  obtain rfl : j = old := hj
  exact Term.snd H _ _

variable [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))

theorem cost (names : BareRun.Named H) : Eval H {old} mark
    (fun x => HeadClock.cast H (charge R (loc R (address R H x)))) := by
  have c := column_read R names (charge_pr.comp loc_pr)
  refine (c.fst mark).bind (numbers H) (S := fun z => HeadClock.cast H z.2 = z.1.2) ?_
  exact eq_mark (x := fun z : (Old V × O H) × Num V => HeadClock.cast H z.2) (y := fun z => z.1.2)
    (Term.snd H _ _) ((Term.snd H _ _).fst _)

theorem priority (M : Thin.Model true (n+1) V) (names : BareRun.Named M.toHeadData) :
    ∃ p : Ranking M.toHeadData,
      OnSquares M (fun x y => (rank R names p).rank x ≤ (rank R names p).rank y) := by
  obtain ⟨p,s⟩ := catalogue M
  refine ⟨p,square ?_⟩
  have d := compare (cost R names)
  have a := converse (P := fun x y => (rank R names p).size x < (rank R names p).size y) d
  have b := converse (P := fun x y => p.code x < p.code y) (compare s)
  refine (d.or ((d.neg.and a.neg).and b.neg)).congr ?_
  intro z
  rw [Ranking.rank,Ranking.rank,Prod.Lex.le_iff,ofLex_toLex,ofLex_toLex]
  change _ ↔ _ ∨ _ ∧ p.code z.1 ≤ p.code z.2
  simp only [not_lt]
  exact or_congr Iff.rfl (and_congr ⟨fun v => le_antisymm v.2 v.1,fun v => ⟨v.ge,v.le⟩⟩ Iff.rfl)
end
end R5WFreeze.Safe
