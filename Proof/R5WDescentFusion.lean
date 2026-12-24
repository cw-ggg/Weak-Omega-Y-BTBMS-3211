import R5WDescentNames
import R4Forest

/-! Fusion of an internally indexed table of records in a thin model. -/
set_option autoImplicit false
namespace R5WDescent
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest Fusion
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {i : ℕ} {ex : Bool} [LinearOrder E]

/-- The sort may be the actual earlier events of a sparse clock. -/
structure Events (V : ℕ → U → U → Prop) (E : Type) [LinearOrder E] where
  code : E → U
  bound : U
  cover : ∀ u, Mem V u bound ↔ ∃ h, code h = u
  order : Def V (up {code} code) (fun z => z.1 ≤ z.2)

variable (C : Events V E) {d : E → Num V → Old V}

def Readable (d : E → Num V → Old V) :=
  Eval V (up {C.code} nat) old (fun z => d z.1 z.2)

theorem Events.le {C : Events V E} {g h : X → E}
    (p : Term Γ (C.code ∘ g)) (q : Term Γ (C.code ∘ h)) :
    Def V Γ (fun x => g x ≤ h x) := by
  apply C.order.comp (fun x => (g x,h x))
  rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
  · exact q
  obtain rfl : j = C.code := hj
  exact p

variable {C}
theorem Readable.read (w : Readable C d) {g : X → E} {n : X → Num V}
    (p : Term Γ (C.code ∘ g)) (q : Term Γ (nat ∘ n)) : Eval V Γ old (fun x => d (g x) (n x)) := by
  apply Eval.comp w (fun x => (g x,n x))
  rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
  · exact q
  obtain rfl : j = C.code := hj
  exact p

theorem Readable.graph (w : Readable C d) :
    Def V (up {nat} old) (fun z => Fusion.Graph d z.1 z.2) := by
  let Γ := up {nat (V := V)} (old (V := V))
  let Δ := up Γ C.code
  have t : Def V (up Δ C.code) (fun z => d z.2 z.1.1.1 = z.1.1.2) := by
    apply Def.comp w (fun z : ((Num V × Old V) × E) × E => ((z.2,z.1.1.1),z.1.1.2))
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩)
    · exact ((Term.snd {nat} old).fst C.code).fst C.code
    · exact (((show Term {nat} (nat (V := V)) from .inl rfl).fst old).fst C.code).fst C.code
    obtain rfl : j = C.code := hj
    exact Term.snd _ _
  have le : Def V (up Δ C.code) (fun z => z.1.2 ≤ z.2) :=
    C.le (g := fun z : ((Num V × Old V) × E) × E => z.1.2) (h := Prod.snd) ((Term.snd Γ C.code).fst C.code) (Term.snd _ _)
  exact ((le.imp t).all C.cover).ex C.cover

theorem Readable.realize (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
    (closed : R4ReverseRecursion.NoNewReals V) (w : Readable C d)
    (total : ∀ n, ∃! y, Fusion.Graph d n y) :
    ∃ v, Admissible M.toHeadData v ∧ ∀ n, Fusion.Graph d n (v n) := by
  obtain ⟨g,onD,atG⟩ := R4ReverseRecursion.sequence M names closed _ w.graph total
  choose v hv using fun n => (total n).exists
  exact ⟨v,⟨g,onD,fun n y => (atG n y).trans ⟨(total n).unique (hv n),
    fun e => e ▸ hv n⟩⟩,hv⟩

theorem Readable.fixed_def (H : HeadData V) (w : Readable C d) :
    letI := numOrder H
    Def V {nat} (Fixed d) := by
  letI := numOrder H
  let Γ := up {nat (V := V)} C.code
  let Δ := up Γ C.code
  let Θ := up Δ (nat (V := V))
  have n : Term {nat} (nat (V := V)) := .inl rfl
  have le : Def V Δ (fun z => z.1.2 ≤ z.2) :=
    C.le (g := fun z : (Num V × E) × E => z.1.2) (h := Prod.snd) ((Term.snd _ _).fst C.code) (Term.snd _ _)
  have lt : Def V Θ (fun z => z.2 < z.1.1.1) :=
    Def.mem (Term.snd _ _) (((n.fst _).fst _).fst _)
  have x : Eval V Θ old (fun z => d z.1.2 z.2) :=
    w.read (g := fun z : ((Num V × E) × E) × Num V => z.1.2) (n := Prod.snd) ((Term.snd _ _).fst _) (Term.snd _ _)
  have y : Eval V Θ old (fun z => d z.1.1.2 z.2) :=
    w.read (g := fun z : ((Num V × E) × E) × Num V => z.1.1.2) (n := Prod.snd) (((Term.snd _ _).fst _).fst _) (Term.snd _ _)
  exact ((le.imp ((lt.imp (y.bind (olds H) x)).all (numbers H))).all C.cover).ex C.cover

/-- The minimum is needed on one actual tail of events, never on an
external class of ordinals. -/
theorem leastValue {P : E → Prop} (p : Def V {C.code} P) (e : ∃ h, P h)
    {v : E → O H} (w : Eval V {C.code} mark v) :
    ∃ g, P g ∧ ∀ t, P t → v g ≤ v t := by
  have q : Def V {mark} (fun a : O H => ∃ g, P g ∧ v g = a) := by
    have t : Def V (up {mark} C.code) (fun z : O H × E => P z.2 ∧ v z.2 = z.1) := by
      apply ((p.fst mark).and w).comp (fun z : O H × E => (z.2,z.1))
      rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
      · exact (show Term {mark} (mark (H := H)) from .inl rfl).fst C.code
      obtain rfl : j = C.code := hj
      exact Term.snd _ _
    exact t.ex C.cover
  obtain ⟨h,ph⟩ := e
  obtain ⟨_,⟨g,pg,rfl⟩,mn⟩ := least_ord q ⟨_,h,ph,rfl⟩
  exact ⟨g,pg,fun t pt => le_of_not_gt fun lt => mn _ lt ⟨t,pt,rfl⟩⟩

/-- The first coordinate is the block size, the second a disambiguating code. -/
structure Ranking (H : HeadData V) where
  size : Old V → O H
  code : Old V → O H
  sizeDef : Eval V {old} mark size
  codeDef : Eval V {old} mark code
  inj : Injective code

namespace Ranking
variable (p : Ranking H)

def rank (r : Old V) : Lex (O H × O H) := toLex (p.size r,p.code r)

theorem injective : Injective p.rank := fun _ _ e => p.inj (congrArg (fun z => (ofLex z).2) e)

theorem sizeFirst (x y : Old V) (h : p.rank x ≤ p.rank y) : p.size x ≤ p.size y := by
  rcases h.lt_or_eq with l|e
  · exact (Prod.Lex.lt_iff.mp l).elim le_of_lt (fun q => q.1.le)
  exact (show p.size x = p.size y from congrArg (fun z => (ofLex z).1) e).le

theorem min (w : Readable C d) (n : Num V) (h : E) :
    ∃ g, h ≤ g ∧ ∀ t, h ≤ t → p.rank (d g n) ≤ p.rank (d t n) := by
  have e : Eval V {C.code} old (fun g => d g n) :=
    w.read (g := id) (n := fun _ => n) (.inl rfl) (Term.const _)
  have read {f : Old V → O H} (a : Eval V {old} mark f) :
      Eval V {C.code} mark (fun g => f (d g n)) := by
    apply Eval.bind (e.fst mark) (olds H) (S := fun z => f z.2 = z.1.2)
    apply Def.comp a (fun z : (E × O H) × Old V => (z.2,z.1.2))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact (Term.snd _ _).fst old
    obtain rfl : j = old := hj
    exact Term.snd _ _
  have tail : Def V {C.code} (fun g => h ≤ g) :=
    C.le (g := fun _ => h) (h := id) (Term.const _) (.inl rfl)
  have sz := read p.sizeDef
  obtain ⟨g,hg,least⟩ := leastValue (C := C) tail ⟨h,le_rfl⟩ sz
  have eq : Def V {C.code} (fun t => p.size (d t n) = p.size (d g n)) := by
    apply Def.comp sz (fun t => (t,p.size (d g n)))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact Term.const (mark (p.size (d g n)))
    obtain rfl : j = C.code := hj
    exact .inl rfl
  obtain ⟨k,⟨hk,ek⟩,low⟩ := leastValue (C := C) (tail.and eq) ⟨g,hg,rfl⟩ (read p.codeDef)
  refine ⟨k,hk,fun t ht => ?_⟩
  rw [rank,rank,Prod.Lex.le_iff,ofLex_toLex,ofLex_toLex,ek]
  exact (least t ht).lt_or_eq.imp_right fun a => ⟨a,low t ⟨ht,a.symm⟩⟩
end Ranking

/-- Choose the least code of each record from the old ordinal catalogue. -/
theorem ranking (M : Thin.Model ex i V)
    {size : Old V → O M.toHeadData} (sm : Eval V {old} mark size) :
    ∃ p : Ranking M.toHeadData, p.size = size := by
  let H := M.toHeadData
  have catalog (r : Old V) : Def V {mark} (fun a => HullCatalog.Value H a r) :=
    HullCatalog.value_def (i := id) (z := fun _ => r) (.inl rfl) (Term.const r.val)
  choose c good low using fun r => least_ord (catalog r) (HullCatalog.all_covered H M.vl r)
  have inj : Injective c := by
    intro x y e
    exact HullCatalog.value_unique (good x) (e.symm ▸ good y)
  let Γ := up {old (V := V)} (mark (H := H))
  have t : Term {old} (old (V := V)) := .inl rfl
  have u : Def V Γ (fun z => HullCatalog.Value H z.2 z.1) :=
    HullCatalog.value_def (Term.snd _ _) (t.fst _)
  have q : Def V Γ (fun z => ∀ a, a < z.2 → ¬ HullCatalog.Value H a z.1) := by
    refine allOrd ?_
    intro Y Δ π m a w
    exact (lt_mark (x := a) (y := fun y => (π y).2) w (m.term (Term.snd _ _))).imp
      (HullCatalog.value_def (i := a) (z := fun y => (π y).1) w (m.term (t.fst _))).neg
  refine ⟨⟨size,c,sm,(u.and q).congr ?_,inj⟩,rfl⟩
  rintro ⟨r,a⟩
  dsimp only
  exact ⟨fun ⟨v,l⟩ => le_antisymm (le_of_not_gt fun lt => low r a lt v)
    (le_of_not_gt fun lt => l _ lt (good r)),by rintro rfl; exact ⟨good r,low r⟩⟩

/-- The internal order has the intended bottom, even when externally ill-founded. -/
@[instance_reducible] def numBot {A : Raw (Tests V)} (h : letI := numOrder H; KeyDecode.Numbers A) :
    letI := numOrder H; OrderBot (Num V) := by
  letI := numOrder H
  exact { bot := A.zero, bot_le := fun x => le_of_not_gt fun l => h.zero x ((h.agree _ _).mpr l) }

theorem Readable.history [Nonempty E] (names : BareRun.Named H) (p : Ranking H)
    {A : Raw (Tests V)} (h : letI := numOrder H; KeyDecode.Numbers A) (w : Readable C d) :
    letI := numOrder H
    letI := numBot (H := H) h
    (∀ g t, g ≤ t → Improves p.rank (d t) (d g)) → History d p.rank A.S := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro later
  refine ⟨inferInstance,h.lt_succ,p.injective,later,p.min w,?_⟩
  intro base step
  apply names.frame.induction _ ((w.fixed_def H).reals H)
  intro n ih
  rcases h.pred n with rfl|⟨j,rfl⟩
  · exact base
  exact step _ (ih j ((h.agree _ _).mpr (h.step j)))

/-- Actual fusion in the head. The sole closure hypothesis is NoNewReals.
No attainment, induction, realization or common stabilization time is postulated. -/
theorem fuse [Nonempty E] (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
    (closed : R4ReverseRecursion.NoNewReals V) (p : Ranking M.toHeadData)
    {A : Raw (Tests V)} (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (w : Readable C d) {L K S : Type} [LinearOrder K] (a : L)
    {T : Table (Old V) L K S} {stage : E → Table (Old V) L K S}
    (lim : Limit stage T d) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ (D : Tails (Num V) (Old V)), (∀ v, Admissible M.toHeadData v → D.admissible v) →
      (∀ g t, g ≤ t → Improves p.rank (d t) (d g)) →
      (∀ g, (stage g).candidate D a (d g)) →
      ∃ v, T.candidate D a v ∧ Admissible M.toHeadData v ∧ ∀ g, Improves p.rank v (d g) := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  intro D valid later earlier
  have hist := w.history names p h later
  obtain ⟨v,ok,read⟩ := w.realize M names closed hist.total
  exact ⟨v,hist.candidate lim earlier read (valid v ok),ok,hist.improves read⟩

#print axioms Events.le
#print axioms Readable.read
#print axioms Readable.graph
#print axioms Readable.realize
#print axioms Readable.fixed_def
#print axioms leastValue
#print axioms Ranking.injective
#print axioms Ranking.sizeFirst
#print axioms Ranking.min
#print axioms ranking
#print axioms Readable.history
#print axioms fuse
end R5WDescent
