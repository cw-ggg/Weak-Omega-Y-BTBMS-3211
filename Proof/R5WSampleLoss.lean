import R5WSamplePrune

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

/-- An envelope need not say which observation belongs to which index, or
which of its entries are used. Each observed loss has some sound support. -/
def Supports (b w : Old V) (Q : Num V → Old V → Prop) :=
  ∀ i y, Mem (part V) y b → ¬ Q i y →
    ∃ j x, Mem (part V) x w ∧ Mem (part V) y x ∧ ∀ z, Mem (part V) z x → ¬ Q j z

/-- The order condition refers only to old objects, not to the run. -/
def CoversLoss (Q : Num V → Old V → Prop) :=
  ∀ b : Old V, ∃ w : Old V, MinimalOnSets (Prune w) ∧ Supports b w Q

theorem supported (names : BareRun.Named M.toHeadData) (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    {Q : Num V → Old V → Prop} (test : Def V (up {nat} old) (fun z => Q z.1 z.2))
    (anti : letI := numOrder M.toHeadData; ∀ i j, i ≤ j → ∀ y, Q j y → Q i y)
    (b : Old V) (ne : ∃ x, Mem (part V) x b) :
    ∃ (e w : Old V), Supports b w Q ∧ ∀ i, ∃ s, Mem (part V) s w ∧ ∀ y,
      Mem (part V) y s ↔ Visited M.toHeadData e i y ∧ ¬ Q i y := by
  let H := M.toHeadData
  letI := numOrder H
  obtain ⟨e,t,im⟩ := M.hc (NatPlus.wObj H) ((H.nameOmega _).mpr rfl) b ne
  obtain ⟨d,a,z⟩ := nodes names h (Q := fun i y => ¬ Q i y) test.neg e t
  obtain ⟨u,c⟩ := R4ReverseRecursion.collect M names (fun i y => d i = y) a (fun _ => ⟨_,rfl⟩)
  obtain ⟨v,f⟩ := PairLex.unionSet H.model u
  obtain ⟨w,g⟩ := PairLex.unionSet H.model v
  have snapshots (i) : ∃ s, Mem (part V) s w ∧ ∀ y,
      Mem (part V) y s ↔ Visited H e i y ∧ ¬ Q i y := by
    obtain ⟨_,m,rfl⟩ := c i
    obtain ⟨s,p,r⟩ := z i
    obtain ⟨l,ml,b⟩ := p.coords.mpr (.inr (rfl : s = s))
    exact ⟨s,(g _).mpr ⟨l,(f _).mpr ⟨d i,m,ml⟩,b⟩,r⟩
  refine ⟨e,w,?_,snapshots⟩
  intro i y my no
  obtain ⟨j,k⟩ := (im y).mp my
  obtain ⟨o,rfl⟩ := NatPlus.numbers H j (t.domain k)
  let l := max i (A.S o)
  obtain ⟨s,ms,r⟩ := snapshots l
  exact ⟨l,s,ms,(r y).mpr ⟨⟨_,(h.step o).trans_le (le_max_right ..),k⟩,
    mt (anti i l (le_max_left ..) y) no⟩,fun x m => ((r x).mp m).2⟩

theorem loss_window (names : BareRun.Named M.toHeadData)
    {Q : Num V → Old V → Prop} (test : Def V (up {nat} old) (fun z => Q z.1 z.2))
    (cover : CoversLoss Q) (b : Old V) : Window b (fun y => ∀ i, Q i y) := by
  let H := M.toHeadData
  let L := fun y => ∃ i, ¬Q i y
  have p : Def V {old} L := by
    refine Def.ex (S := fun z : Old V × Num V => ¬ Q z.2 z.1) ?_ (numbers H)
    apply test.neg.comp Prod.swap
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact (show Term {old} (old (V := V)) from .inl rfl).fst nat
    obtain rfl : j = nat := hj
    exact Term.snd _ _
  obtain ⟨w,wf,h⟩ := cover b
  obtain ⟨s,ms⟩ := prune names w wf p
  obtain ⟨u,f⟩ := PairLex.unionSet H.model s
  have test' : Bare.Endpoint.Local.Def H {old} (fun y => ¬ Mem (part V) y u) :=
    (Bare.Endpoint.Local.Def.mem (show Bare.Endpoint.Local.Term H {old} (old (V := V)) from .inl rfl) (.const _ (.old u.property))).neg
  obtain ⟨d,r⟩ := R5WFreeze.Safe.slice test' b
  refine ⟨d,fun y m => (r y m).trans ?_⟩
  constructor
  · intro no i
    by_contra fail
    obtain ⟨j,x,mx,my,k⟩ := h i y m fail
    exact no ((f y).mpr ⟨x,(ms x).mpr ⟨mx,fun z l => ⟨j,k z l⟩⟩,my⟩)
  intro all inside
  obtain ⟨x,mx,my⟩ := (f y).mp inside
  obtain ⟨j,k⟩ := ((ms x).mp mx).2 y my
  exact k (all j)

theorem loss_members (run : P.run g) (ne : Nonempty (Set.Iio t))
    {p : Num V → Set.Iio t} (read : ReadableAt D p) (cof : Cofinal M.toHeadData p)
    (s : CoversLoss (Bit P g p)) : ∀ b, Window b (P.actual (view V g) t).member := by
  intro b
  obtain ⟨x,h⟩ := loss_window P.names (bit_def P g read) s b
  refine ⟨x,fun y m => (h y m).trans ?_⟩
  constructor
  · intro all
    obtain ⟨k,f⟩ := bit_limit run ne cof y
    letI := numOrder M.toHeadData
    exact (f k le_rfl).mp (all k)
  exact fun q i => (P.inter run t ne y).mp q _ (p i).property

/-- Only the chain condition on the containing family is extra. -/
theorem plain (run : P.run g) (ne : Nonempty (Set.Iio t))
    (many : ∀ i, i < t → ∃ j, i < j ∧ j < t) (small : ¬ Wide M.toHeadData (events F D) t) :
    ∃ p : Num V → Set.Iio t, ReadableAt D p ∧ Cofinal M.toHeadData p ∧
      (∀ b : Old V, (∃ x, Mem (part V) x b) → ∃ w : Old V, Supports b w (Bit P g p)) ∧
      (CoversLoss (Bit P g p) → ∀ b, Window b (P.actual (view V g) t).member) := by
  letI := numOrder M.toHeadData
  obtain ⟨p,m,r,c,_⟩ := R5WLimits.probe run ne many small
  refine ⟨p,r,c,?_,loss_members run ne r c⟩
  intro b h
  obtain ⟨_,w,q,_⟩ := supported P.names P.h (bit_def P g r)
    (fun _ _ l y t => prior_pick M P run (m l) y t) b h
  exact ⟨w,q⟩
end R5WSample
