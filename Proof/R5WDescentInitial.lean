import R5WDescentTerminal

/-! The initial bad fibre can change name. At a limit only the final
constant-name interval before the event is fused. -/
set_option autoImplicit false
namespace R5WDescent
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest Fusion
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {i : ℕ} {ex : Bool} [LinearOrder E] {C : Events V E}
  {T : E → Fibre H K S} {A : Raw (Tests V)} {d : E → Num V → Old V}

/-- Any final interval of an existing history is again readable. -/
theorem Readable.tail (H : HeadData V) (w : Readable C d) (g : E) :
    ∃ B : Events V (Set.Ici g), Readable B (fun t => d t.val) := by
  have test : Def V {C.code} (fun t => g ≤ t) :=
    C.le (g := fun _ => g) (h := id) (Term.const _) (.inl rfl)
  obtain ⟨b,sub,eq⟩ := test.separate H C.bound (fun k => (C.cover _).mpr ⟨k,rfl⟩)
  let c := fun t : Set.Ici g => C.code t.val
  have order : Def V (up {c} c) (fun z => z.1 ≤ z.2) :=
    C.le (g := fun z : Set.Ici g × Set.Ici g => z.1.val) (h := fun z => z.2.val)
      ((show Term {c} c from .inl rfl).fst _) (Term.snd _ _)
  have cover (u) : Mem V u b ↔ ∃ t, c t = u := by
    constructor
    · intro m
      obtain ⟨t,rfl⟩ := (C.cover _).mp (sub _ m)
      exact ⟨⟨t,(eq t).mp m⟩,rfl⟩
    rintro ⟨t,rfl⟩
    exact (eq _).mpr t.property
  refine ⟨⟨c,b,cover,order⟩,?_⟩
  exact w.read (g := fun z : Set.Ici g × Num V => z.1.val) (n := Prod.snd)
    ((show Term {c} c from .inl rfl).fst _) (Term.snd _ _)

def tailLimit {R I L : Type} {stage : E → Table R L K S} {endT : Table R L K S}
    {out : E → I → R} (l : Limit stage endT out) (g : E) :
    Limit (fun t : Set.Ici g => stage t.val) endT (fun t => out t.val) where
  selected t r := ∀ u, u ≤ t.val → l.selected u r
  retained _ _ le i u lt := l.retained _ _ (lt.trans le) i
  member r all := l.member r (fun t => all ⟨max t g,le_max_right _ _⟩ t (le_max_left _ _))
  row r mem := by
    obtain ⟨u,h⟩ := l.row r mem
    exact ⟨⟨max u g,le_max_right _ _⟩,fun t le => h _ ((le_max_left _ _).trans le)⟩

/-- A single old ordinal per event is enough for the minimum calculation,
including a reserved code for no residual parent. -/
structure FirstNames (H : HeadData V) (C : Events V E) (β : E → Label H) where
  value : E → O H
  small : Eval V {C.code} mark value
  strict : ∀ g t, value g < value t ↔ β g < β t

variable {β : E → Label H}

theorem FirstNames.less (b : FirstNames H C β) :
    Def V (up {C.code} C.code) (fun z => β z.1 < β z.2) := by
  let Γ := up {C.code} C.code
  have l : Eval V Γ mark (fun z => b.value z.1) := b.small.fst _
  have r : Eval V Γ mark (fun z => b.value z.2) := by
    apply b.small.comp Prod.snd
    rintro _ (j : _ = C.code)
    rw [j]; exact Term.snd _ _
  refine Def.congr (P := fun z : E × E => b.value z.1 < b.value z.2) ?_ (fun z => b.strict z.1 z.2)
  refine l.bind (bounded H) (S := fun z => z.2 < b.value z.1.2) ?_
  exact (r.fst mark).bind (bounded H) (S := fun z => z.1.2 < z.2)
    (Def.mem ((Term.snd Γ mark).fst mark) (Term.snd _ _))

def Ahead {I P R : Type} [LinearOrder I] [LinearOrder P] (rank : R → P)
    (β : E → Label H) (out : E → I → R) (t g : E) :=
  β t ≤ β g ∧ (β g ≤ β t → Improves rank (out t) (out g))

theorem recorded (b : FirstNames H C β) (w : Readable C d) (p : Ranking H) :
    letI := numOrder H
    Def V {C.code} (fun t => ∀ g, g < t → Ahead p.rank β d t g) := by
  letI := numOrder H
  have flip : Def V (up {C.code} C.code) (fun z => β z.2 < β z.1) := by
    apply b.less.comp (fun z : E × E => (z.2,z.1))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact (show Term {C.code} C.code from .inl rfl).fst _
    obtain rfl : j = C.code := hj
    exact Term.snd _ _
  have less : Def V (up {C.code} C.code) (fun z => z.2 < z.1) := C.order.neg.congr fun _ => not_le
  exact (less.imp ((flip.neg.congr (fun _ => not_lt)).and
    ((b.less.neg.congr (fun _ => not_lt)).imp (w.pair_def p)))).all C.cover

variable [LinearOrder K]

/-- At a first failure the proposed output can be arbitrary. Only events with
some actual candidate are required to have a valid selection. -/
structure Initial [LinearOrder (Num V)] [OrderBot (Num V)] (C : Events V E)
    (c : Carrier T) (β : E → Label H) (D : Tails (Num V) (Old V)) (p : Ranking H)
    (d : E → Num V → Old V) : Prop where
  read : Readable C d
  bit : Def V {C.code} (fun t => ∃ a v, (T t).candidate D a v)
  choose : ∀ t, (∃ a v, (T t).candidate D a v) → (T t).leastBad D (β t) ∧
    Best (T t) D p.rank (β t) (d t) ∧ ∀ n, c.chosen t (d t n)

/-- Propagate the initial column across all cuts. At a successor a drop changes
its name, while equality allows comparison of the whole previous column. -/
theorem initial (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
    (closed : ClosedAtLimits M.toHeadData d) (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    {T : E → Fibre M.toHeadData K S} (c : Carrier T) (cuts : Cursors M.toHeadData T)
    {β : E → Label M.toHeadData} (m : Stamped C) (b : FirstNames M.toHeadData C β)
    (p : Ranking M.toHeadData) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible M.toHeadData →
    Initial C c β D p d →
    (∀ t, (∀ u, ¬u < t) → ∃ a v, (T t).candidate D a v) →
    (∀ u t, u < t → (∀ g, g < t → g ≤ u) → Shift (T u) (T t) (β u)) →
    ∀ t, (T t).leastBad D (β t) ∧ Best (T t) D p.rank (β t) (d t) ∧
      (∀ n, c.chosen t (d t n)) ∧ ∀ g, g < t → Ahead p.rank β d t g := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm q start move
  have pr := priority p h D (by rw [adm]; exact fun _ x => x)
  have small : Def V {C.code} (fun t => (T t).leastBad D (β t) ∧
      Best (T t) D p.rank (β t) (d t) ∧ (∀ n, c.chosen t (d t n)) ∧
      ∀ g, g < t → Ahead p.rank β d t g) := by
    apply (q.bit.and (recorded b q.read p)).congr
    intro t
    constructor
    · rintro ⟨ok,prior⟩
      obtain ⟨low,best,sel⟩ := q.choose t ok
      exact ⟨low,best,sel,prior⟩
    exact fun ⟨_,best,_,prior⟩ => ⟨⟨_,_,best.valid⟩,prior⟩
  apply m.induction H small
  intro t ih
  by_cases first : ∀ g, ¬g < t
  · obtain ⟨least,best,sel⟩ := q.choose t (start t first)
    exact ⟨least,best,sel,fun g l => (first g l).elim⟩
  by_cases last : ∃ u, u < t ∧ ∀ g, g < t → g ≤ u
  · obtain ⟨u,ut,prior⟩ := last
    obtain ⟨_,best,sel,prev⟩ := ih u ut
    have mem (n) : (T t).member (d u n) := by
      apply c.full _ ⟨⟨u,ut⟩⟩
      intro g gt
      rcases (prior g gt).eq_or_lt with rfl|l
      · exact sel n
      exact c.earlier _ _ (best.valid.2.1 n).1 _ l
    have moved := (move _ _ ut prior).moved h adm best.valid mem
    obtain ⟨j,_,v,cand,_⟩ := moved.tail
    obtain ⟨least,new,picked⟩ := q.choose t ⟨_,v,cand⟩
    obtain ⟨le,keep⟩ := moved.initial least
    refine ⟨least,new,picked,fun g gt => ?_⟩
    rcases (prior g gt).eq_or_lt with rfl|l
    · exact ⟨le,fun rev => new.improves (keep (le_antisymm le rev))⟩
    obtain ⟨before,imp⟩ := prev _ l
    refine ⟨le.trans before,fun rev => ?_⟩
    exact pr.compose new.valid.1 best.valid.1
      (new.improves (keep (le_antisymm le (before.trans rev)))) (imp (rev.trans le))
  have many : ∀ g, g < t → ∃ u, g < u ∧ u < t := by
    intro g gt
    by_contra no
    exact last ⟨g,gt,fun u ut => le_of_not_gt fun l => no ⟨u,l,ut⟩⟩
  obtain ⟨g,ng⟩ := not_forall.mp first
  have gt : g < t := not_not.mp ng
  letI : Nonempty (Set.Iio t) := ⟨⟨g,gt⟩⟩
  have prior : Def V {C.code} (fun u => u < t) :=
    (Def.mem (.inl rfl : Term {C.code} C.code) (Term.const (C.code t))).congr fun u => m u t
  obtain ⟨u,ut,mn⟩ := leastValue (C := C) prior ⟨g,gt⟩ b.small
  have low (z) (zt : z < t) : β u ≤ β z :=
    le_of_not_gt fun l => (mn z zt).not_gt ((b.strict _ _).mpr l)
  let j : Set.Iio t := ⟨u,ut⟩
  let J := Set.Ici j
  have same (z : J) : β z.val.val = β u := by
    refine le_antisymm ?_ (low _ z.val.property)
    rcases (show u ≤ z.val.val from z.property).eq_or_lt with e|l
    · exact (congrArg β e.symm).le
    exact ((ih _ z.val.property).2.2.2 u l).1
  have improve (x y : J) (le : x ≤ y) : Improves p.rank (d y.val.val) (d x.val.val) := by
    rcases le.eq_or_lt with rfl|l
    · exact fun _ _ => le_rfl
    exact ((ih _ y.val.property).2.2.2 _ l).2 ((same x).trans (same y).symm).le
  obtain ⟨B,read⟩ := q.read.before H m t
  obtain ⟨F,readF⟩ := read.tail H j
  obtain ⟨lim⟩ := cuts.limit h c t inferInstance many d (fun z l => (ih z l).2.2.1)
  letI : Nonempty J := ⟨⟨j,le_rfl⟩⟩
  have old (z : J) : (T z.val.val).candidate D (β u) (d z.val.val) := by
    rw [← same z]
    exact (ih _ z.val.property).2.1.valid
  have hist := readF.history names p h improve
  choose v readV using fun n => (hist.total n).exists
  have ad : Admissible H v := by
    apply closed t inferInstance many (fun z l => by rw [← adm]; exact (ih z l).2.1.valid.1)
    intro n
    obtain ⟨k,eq⟩ := readV n
    exact ⟨k.val,fun z l => eq ⟨z,k.property.trans l⟩ l⟩
  have cand := hist.candidate (tailLimit lim j) old readV (show D.admissible v by rw [adm]; exact ad)
  have imp := hist.improves readV
  obtain ⟨least,new,picked⟩ := q.choose t ⟨_,v,cand⟩
  have le : β t ≤ β u := least.2 _ _ ⟨v,cand,rfl⟩
  refine ⟨least,new,picked,fun z zt => ⟨le.trans (low _ zt),fun rev => ?_⟩⟩
  have e := le_antisymm le ((low z zt).trans rev)
  have nv := new.improves (v := v) (by rw [e]; exact cand)
  rcases le_or_gt u z with l|l
  · exact pr.compose new.valid.1 cand.1 nv (imp ⟨⟨z,zt⟩,l⟩)
  have vu := pr.compose new.valid.1 cand.1 nv (imp ⟨j,le_rfl⟩)
  exact pr.compose new.valid.1 (ih u ut).2.1.valid.1 vu
    (((ih u ut).2.2.2 z l).2 (rev.trans le))

#print axioms Readable.tail
#print axioms tailLimit
#print axioms FirstNames.less
#print axioms recorded
#print axioms initial
end R5WDescent
