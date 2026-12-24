import R5WSampleSerial

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5WSample
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {A : Raw (Tests V)} {d : Num V → Old V}
open HullTriangle

def Visited (H : HeadData V) (e : Old V) (i : Num V) (y : Old V) :=
  letI := numOrder H
  ∃ j, j < i ∧ At H e j y

theorem visited_def (H : HeadData V) (e : Old V) :
    Def V (up {nat} old) (fun z => Visited H e z.1 z.2) := by
  letI := numOrder H
  have a : Term {nat} (nat (V := V)) := .inl rfl
  refine Def.ex (S := fun z : (Num V × Old V) × Num V => z.2 < z.1.1 ∧ At H e z.2 z.1.2) ?_ (numbers H)
  exact (Def.mem (Term.snd _ _) ((a.fst old).fst nat)).and
    (at_def H (g := fun _ => e) (j := Prod.snd) (r := fun z : (Num V × Old V) × Num V => z.1.2)
      (Term.const _) (Term.snd _ _) ((Term.snd _ _).fst _))

theorem finite (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    {Q : Old V → Prop} (test : Def V {old} Q) (e : Old V)
    (total : Graph.OnDomain (part V) e (NatPlus.wObj H)) : ∀ i, ∃ s : Old V,
      ∀ y, Mem (part V) y s ↔ Visited H e i y ∧ Q y := by
  letI := numOrder H
  have small : Def V {nat} (fun i => ∃ s : Old V, ∀ y, Mem (part V) y s ↔ Visited H e i y ∧ Q y) := by
    have a : Term {nat} (nat (V := V)) := .inl rfl
    refine exOld H ?_
    intro X Γ n m s p
    refine allOld H ?_
    intro Y Δ π l y b
    refine (Def.mem b (l.term p)).iff (Def.and ?_ (test.comp y (by rintro _ rfl;exact b)))
    apply (visited_def H e).comp (fun z => (n (π z),y z))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact b
    obtain rfl : j = nat := hj
    exact (m.trans l).term a
  apply names.frame.induction _ (small.reals H)
  intro i ih
  rcases h.pred i with rfl|⟨j,rfl⟩
  · refine ⟨obj H (zero H),fun y => iff_of_false (HeadClock.empty H y) ?_⟩
    rintro ⟨⟨k,l,_⟩,_⟩
    exact h.zero _ ((h.agree _ _).mpr l)
  obtain ⟨s,hs⟩ := ih j ((h.agree _ _).mpr (h.step j))
  obtain ⟨x,mx,un⟩ := total.2 _ (NatPlus.mem H j)
  have step (y) : Visited H e (A.S j) y ↔ Visited H e j y ∨ y = x := by
    constructor
    · rintro ⟨k,l,m⟩
      rcases ((h.lt_succ _ _).mp l).eq_or_lt with rfl|lt
      · exact .inr (un _ m)
      exact .inl ⟨_,lt,m⟩
    rintro (⟨k,l,m⟩|rfl)
    · exact ⟨k,l.trans (h.step _),m⟩
    exact ⟨_,h.step _,mx⟩
  by_cases ok : Q x
  · obtain ⟨v,p⟩ := Image.double H.model x x
    obtain ⟨u,q⟩ := Image.double H.model s v
    obtain ⟨t,f⟩ := PairLex.unionSet H.model u
    refine ⟨t,fun y => ?_⟩
    rw [f,step]
    constructor
    · rintro ⟨z,m,l⟩
      rcases (q z).mp m with rfl|rfl
      · exact ((hs y).mp l).imp_left Or.inl
      obtain rfl := ((p y).mp l).elim id id
      exact ⟨.inr rfl,ok⟩
    rintro ⟨l|rfl,a⟩
    · exact ⟨s,(q _).mpr (.inl rfl),(hs _).mpr ⟨l,a⟩⟩
    exact ⟨v,(q _).mpr (.inr rfl),(p _).mpr (.inl rfl)⟩
  refine ⟨s,fun y => ?_⟩
  rw [hs,step]
  exact and_congr_left fun a => (or_iff_left fun eq : y = x => ok (eq ▸ a)).symm

/-- A vertex includes its internal index. Equal early readings can therefore
be transient even when they are repeated for nonstandard lengths. -/
def Node (H : HeadData V) (e : Old V) (Q : Num V → Old V → Prop) (i : Num V) (x : Old V) :=
  ∃ s, Graph.Pair (part V) x (OldInduction.old H i) s ∧
    ∀ y, Mem (part V) y s ↔ Visited H e i y ∧ Q i y

theorem nodes (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    {Q : Num V → Old V → Prop} (test : Def V (up {nat} old) (fun z => Q z.1 z.2))
    (e : Old V) (total : Graph.OnDomain (part V) e (NatPlus.wObj H)) :
    ∃ d, Eval V {nat} old d ∧ ∀ i, Node H e Q i (d i) := by
  have each (i) : ∃ x, Node H e Q i x := by
    have a : Def V {old} (Q i) := by
      apply test.comp (fun y => (i,y))
      rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
      · exact .inl rfl
      obtain rfl : j = nat := hj
      exact Term.const i.val
    obtain ⟨s,p⟩ := finite names h a e total i
    obtain ⟨x,b⟩ := Image.pair H.model (OldInduction.old H i) s
    exact ⟨x,s,b,p⟩
  choose d v using each
  refine ⟨d,?_,v⟩
  let Γ := up {nat (V := V)} (old (V := V))
  have a : Term {nat} (nat (V := V)) := .inl rfl
  have small : Def V Γ (fun z => Node H e Q z.1 z.2) := by
    refine exOld H ?_
    intro X Δ π m s p
    refine (pair_old_def (H := H) (z := fun z => (π z).2) (x := fun z => OldInduction.old H (π z).1) (y := s)
      (m.term (Term.snd _ _)) (m.term (a.fst old)) p).and (allOld H ?_)
    intro Y Θ ρ l y b
    refine (Def.mem b (l.term p)).iff ?_
    apply ((visited_def H e).and test).comp (fun z => ((π (ρ z)).1,y z))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact b
    obtain rfl : j = nat := hj
    exact (m.trans l).term (a.fst old)
  apply small.congr
  rintro ⟨i,x⟩
  constructor
  · rintro ⟨s,p,f⟩
    obtain ⟨t,q,r⟩ := v i
    obtain rfl := Image.ext H.model (fun y => (f y).trans (r y).symm)
    exact Image.pair_unique H.model q p
  intro l
  exact (show d i = x from l) ▸ v i
end R5WSample
