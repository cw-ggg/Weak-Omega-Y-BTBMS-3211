import R5WSampleFinite

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5WSample
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {A : Raw (Tests V)} {d : Num V → Old V}
variable {n : ℕ} {M : Thin.Model true (n+1) V}

def Reads (x y : Old V) := ∃ i s, Graph.Pair (part V) x i s ∧ Mem (part V) y s

theorem outputs (M : Thin.Model true (n+1) V) (b w : Old V) :
    ∃ o : Old V, ∀ x y, Mem (part V) x w → Mem (part V) y b →
      (Graph.Entry (part V) o x y ↔ Reads x y) := by
  let H := M.toHeadData
  have a : Bare.Endpoint.Local.Term H {old} (old (V := V)) := .inl rfl
  have k : OnSquares M Reads := by
    refine R5WFreeze.Safe.square ?_
    refine R5WFreeze.Safe.exOld H ?_
    intro X Γ π l i h
    refine R5WFreeze.Safe.exOld H ?_
    intro Y Δ ρ m s j
    exact (R5WFreeze.Safe.pair_old_def (z := fun z => (π (ρ z)).1) (x := i ∘ ρ) (y := s)
      ((l.trans m).term (a.fst old)) (m.term h) j).and
      (Bare.Endpoint.Local.Def.mem ((l.trans m).term (Bare.Endpoint.Local.Term.snd H _ _)) j)
  obtain ⟨z,g⟩ := Image.double H.model b w
  obtain ⟨u,t⟩ := PairLex.unionSet H.model z
  obtain ⟨o,f⟩ := k.restrict u
  refine ⟨o,fun x y mx my => ?_⟩
  have left := (t _).mpr ⟨_,(g _).mpr (.inr rfl),mx⟩
  have right := (t _).mpr ⟨_,(g _).mpr (.inl rfl),my⟩
  rw [f,and_iff_right left,and_iff_right right]

def Diagram (H : HeadData V) (e b : Old V) (Q : Num V → Old V → Prop)
    (d : Num V → Old V) (w o : Old V) :=
  Eval V {nat} old d ∧ (∀ i, Node H e Q i (d i) ∧ Mem (part V) (d i) w) ∧
    ∀ x y, Mem (part V) x w → Mem (part V) y b → (Graph.Entry (part V) o x y ↔ Reads x y)

theorem diagram (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    {Q : Num V → Old V → Prop} (test : Def V (up {nat} old) (fun z => Q z.1 z.2))
    (e b : Old V) (total : Graph.OnDomain (part V) e (NatPlus.wObj M.toHeadData)) :
    ∃ d w o, Diagram M.toHeadData e b Q d w o := by
  obtain ⟨d,f,p⟩ := nodes names h test e total
  obtain ⟨w,u⟩ := R4ReverseRecursion.collect M names (fun i y => d i = y) f (fun _ => ⟨_,rfl⟩)
  obtain ⟨o,r⟩ := outputs M b w
  refine ⟨d,w,o,f,fun i => ⟨p i,?_⟩,r⟩
  obtain ⟨_,l,rfl⟩ := u i
  exact l

/-- Only a local overestimate of the consecutive pairs is requested. -/
def Steps (H : HeadData V) (A : Raw (Tests V)) (Q : Num V → Old V → Prop) :=
  ∀ b : Old V, (∃ x, Mem (part V) x b) → ∀ e : Old V,
    Graph.OnDomain (part V) e (NatPlus.wObj H) → (∀ y, Mem (part V) y b ↔ ∃ i, At H e i y) →
    ∀ d w o, Diagram H e b Q d w o → ∃ r : Old V, Consistent b w r o ∧
      ∀ i, Graph.Entry (part V) r (d (A.S i)) (d i)

theorem window (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    {Q : Num V → Old V → Prop} (test : Def V (up {nat} old) (fun z => Q z.1 z.2))
    (steps : Steps M.toHeadData A Q) (P : Old V → Prop)
    (conv : letI := numOrder M.toHeadData; ∀ y, ∃ k, ∀ i, k ≤ i → (Q i y ↔ P y))
    (b : Old V) : Window b P := by
  let H := M.toHeadData
  letI := numOrder H
  by_cases ne : ∃ x, Mem (part V) x b
  swap
  · exact ⟨b,fun y m => (ne ⟨y,m⟩).elim⟩
  obtain ⟨e,t,im⟩ := M.hc (NatPlus.wObj H) ((H.nameOmega _).mpr rfl) b ne
  have enum (y) : Mem (part V) y b ↔ ∃ i, At H e i y := by
    rw [im]
    constructor
    · rintro ⟨j,l⟩
      obtain ⟨i,rfl⟩ := NatPlus.numbers H _ (t.domain l)
      exact ⟨i,l⟩
    exact fun ⟨_,m⟩ => ⟨_,m⟩
  obtain ⟨d,w,o,v⟩ := diagram names h test e b t
  obtain ⟨r,c,f⟩ := steps b ne e t enum d w o v
  refine recover H h b w r o v.1 (fun i => ⟨(v.2.1 i).2,f i⟩) c P ?_
  intro y m
  obtain ⟨j,q⟩ := (enum y).mp m
  obtain ⟨k,u⟩ := conv y
  refine ⟨max (A.S j) k,fun i l => ?_⟩
  obtain ⟨a,z⟩ := max_le_iff.mp l
  obtain ⟨⟨s,p,g⟩,ins⟩ := v.2.1 i
  rw [v.2.2 _ _ ins m,← u i z]
  have visit : Visited H e i y := ⟨j,(h.step _).trans_le a,q⟩
  constructor
  · rintro ⟨_,_,l,t⟩
    obtain ⟨_,rfl⟩ := p.injective l
    exact ((g y).mp t).2
  exact fun x => ⟨_,s,p,(g y).mpr ⟨visit,x⟩⟩
end R5WSample
