import R5WSampleChain

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5WSample
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {A : Raw (Tests V)} {d : Num V → Old V}
open R5WChart
variable {n : ℕ} {M : Thin.Model true (n+1) V} {K S X : Type} [LinearOrder K]
  {F : Source M.toHeadData n X} {D : Five M.toHeadData (n+2)}
  {P : Setup (events F D) M.toHeadData n K S} {t : Event F} {g : U}

/-- Forget the indices of a given old table, retaining just the growing
sets of excluded records. -/
theorem from_table (names : BareRun.Named M.toHeadData) (b f : Old V)
    (anti : letI := numOrder M.toHeadData; ∀ i j, i ≤ j → ∀ y, Mem (part V) y b →
      At M.toHeadData f j y → At M.toHeadData f i y) :
    ∃ w : Old V, Chain w ∧ ∀ i, ∃ x, Mem (part V) x w ∧
      ∀ y, Mem (part V) y x ↔ Mem (part V) y b ∧ ¬ At M.toHeadData f i y := by
  let H := M.toHeadData
  letI := numOrder H
  let L := fun (i : Num V) (x : Old V) => ∀ y, Mem (part V) y x ↔ Mem (part V) y b ∧ ¬At H f i y
  have each (i) : ∃ x, L i x := by
    obtain ⟨x,e⟩ := H.model.separate (.neg (Graph.entry 6 7 0)) (.neg (Pure.entry_matrix _ _ _))
      (by intro h;have := Pure.entry_slots 6 7 0 2 h;omega)
      (update (update (fun _ => b) 6 f) 7 (OldInduction.old H i)) (fun _ _ => False)
    simp (disch := decide) only [Formula.Real,Graph.entry_real,update_self,update_of_ne] at e
    exact ⟨x,e⟩
  choose d a using each
  have loc : Bare.Endpoint.Local.Def H (up {nat} old) (fun z => L z.1 z.2) := by
    have t : Bare.Endpoint.Local.Term H {nat} (nat (V := V)) := .inl rfl
    refine R5WFreeze.Safe.allOld H ?_
    intro X Γ π m y l
    exact (Bare.Endpoint.Local.Def.mem l (m.term (Bare.Endpoint.Local.Term.snd H _ _))).iff
      ((Bare.Endpoint.Local.Def.mem l (.const _ (.old b.property))).and
        (R5WFreeze.Safe.at_def H (g := fun _ => f) (j := Prod.fst ∘ π) (r := y)
          (.const _ (.old f.property)) (m.term (t.fst old)) l).neg)
  have agree (i x) : L i x ↔ d i = x :=
    ⟨fun h => Image.ext H.model fun y => (a i y).trans (h y).symm,fun h => h ▸ a i⟩
  have ev : Eval V {nat} old d := loc.forget.congr fun _ => agree _ _
  obtain ⟨u,h⟩ := R4ReverseRecursion.collect M names (fun i x => d i = x) ev (fun _ => ⟨_,rfl⟩)
  have test : Bare.Endpoint.Local.Def H {old} (fun x => ∃ i, L i x) := by
    refine Bare.Endpoint.Local.Def.ex (S := fun z : Old V × Num V => L z.2 z.1) ?_
      (Bare.Endpoint.Local.numbers H)
    apply loc.comp Prod.swap
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact (show Bare.Endpoint.Local.Term H {old} (old (V := V)) from .inl rfl).fst nat
    obtain rfl : j = nat := hj
    exact Bare.Endpoint.Local.Term.snd H _ _
  obtain ⟨c,t⟩ := R5WFreeze.Safe.slice test u
  obtain ⟨w,e⟩ := H.model.separate (bel 0 6) (.mem _ _)
    (by simp [bel,Formula.free]) (update (fun _ => u) 6 c) (fun _ _ => False)
  simp (disch := decide) only [bel,Formula.Real,update_self,update_of_ne] at e
  refine ⟨w,chain_range H w ev ?_ ?_,fun i => ?_⟩
  · intro i j l y m
    obtain ⟨my,no⟩ := (a i y).mp m
    exact (a j y).mpr ⟨my,mt (anti i j l y my) no⟩
  · intro x m
    obtain ⟨mx,l⟩ := (e x).mp m
    obtain ⟨i,p⟩ := (t x mx).mp l
    exact ⟨i,(agree _ _).mp p⟩
  obtain ⟨_,m,rfl⟩ := h i
  exact ⟨d i,(e _).mpr ⟨m,(t _ m).mpr ⟨i,a i⟩⟩,a i⟩

theorem of_squares (run : P.run g) {p : Num V → Set.Iio t}
    (mono : letI := numOrder M.toHeadData; Monotone p)
    (sq : OnSquares M (fun x y => ∃ i, OldInduction.old M.toHeadData i = x ∧
      view V g (P.tick (p i).val (R5WClock.merge M.toHeadData)) y)) :
    CoversLoss (Bit P g p) := by
  let H := M.toHeadData
  letI := numOrder H
  intro b
  obtain ⟨z,h⟩ := Image.double H.model b (NatPlus.wObj H)
  obtain ⟨u,l⟩ := PairLex.unionSet H.model z
  obtain ⟨r,c⟩ := sq.restrict u
  have atR (i) (y) (m : Mem (part V) y b) : At H r i y ↔ Bit P g p i y := by
    have left := (l _).mpr ⟨_,(h _).mpr (.inr rfl),NatPlus.mem H i⟩
    have right := (l _).mpr ⟨_,(h _).mpr (.inl rfl),m⟩
    rw [At,c,and_iff_right left,and_iff_right right]
    simp only [P.merge_eq run]
    exact ⟨fun ⟨_,e,q⟩ => (OldInduction.old_inj H e) ▸ q,fun q => ⟨i,rfl,q⟩⟩
  obtain ⟨w,a,k⟩ := from_table P.names b r (fun i j l y m v =>
    (atR i y m).mpr (prior_pick M P run (mono l) y ((atR j y m).mp v)))
  refine ⟨w,chain_min H w a,fun i y m no => ?_⟩
  obtain ⟨x,mx,f⟩ := k i
  refine ⟨i,x,mx,(f y).mpr ⟨m,mt (atR i y m).mp no⟩,fun z mz => ?_⟩
  obtain ⟨b,d⟩ := (f z).mp mz
  exact mt (atR _ _ b).mpr d
end R5WSample
