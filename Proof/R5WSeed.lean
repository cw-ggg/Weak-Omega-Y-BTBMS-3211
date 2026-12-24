import R5WSeedSupport
import R5WRead

/-! Closed-pool selection and the zero fibre. The first table may be
constructed after the actual column of selected closed roots is known. -/
set_option autoImplicit false
namespace R5WSeed
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HeadClock R4Forest R5WDescent R5WCode R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U K L J S : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {A : Raw (Tests V)}
  [LinearOrder K] [LinearOrder L] [LinearOrder J]
  {C : Table (Old V) Unit L J} {F : Fibre H K S} {u : Num V → Old V}
  {n k : ℕ} {ex : Bool} {M : Thin.Model ex k V}

/-- All nonmembers have the bottom key, so an edge out of a nonmember
is impossible. Off the old domain no comparison formula is needed. -/
noncomputable def lifted (H : HeadData V) (C : Table (Old V) Unit L J) : Fibre H (WithBot L) J := by
  classical
  exact ⟨C.member,fun _ => ⊥,fun x => if C.member x then ↑(C.key x) else ⊥,C.size⟩

omit [LinearOrder J] in
theorem lifted_lt (H : HeadData V) (C : Table (Old V) Unit L J) (x y : Old V) :
    (lifted H C).key y < (lifted H C).key x ↔
      (C.member x ∧ ¬C.member y) ∨ (C.member x ∧ C.member y ∧ C.key y < C.key x) := by
  by_cases a : C.member x <;> by_cases b : C.member y <;> simp [lifted,a,b]

omit [LinearOrder J] in
theorem ClosedGraph.sheet (w : ClosedGraph V C) (H : HeadData V)
    {E : Type} [LinearOrder E] (e : Events V E) :
    Sheet e (fun _ => lifted H C) (fun _ => ⊥) := by
  constructor
  · exact (Def.mem (Term.snd _ _) (Term.const w.domain.val)).congr fun z =>
      (w.inside z.2).trans ⟨fun a => ⟨a,rfl⟩,And.left⟩
  let Γ := up {e.code} (old (V := V))
  have x : Term (up Γ (old (V := V))) (fun z => z.2.val) := Term.snd _ _
  have y := (Term.snd {e.code} (old (V := V))).fst (old (V := V))
  have hit := HullTriangle.entry_old_def (H := H) (z := fun _ => w.relation) (x := Prod.snd)
    (y := fun z => z.1.2) (Term.const _) x y
  exact (((Def.mem x (Term.const w.domain.val)).and (Def.mem y (Term.const w.domain.val)).neg).or
    hit).congr fun z => (or_congr (and_congr (w.inside _) (not_congr (w.inside _)))
      (w.edge _ _)).trans (lifted_lt H C _ _).symm

omit [LinearOrder J] in
theorem ClosedGraph.localEdge (w : ClosedGraph V C) (M : Thin.Model ex k V) :
    OnSquares M (Edge (lifted M.toHeadData C) ⊥) := by
  apply of_old
  intro b
  refine ⟨w.relation,fun x y _ _ => ?_⟩
  rw [w.edge,Edge,lifted_lt]
  change _ ↔ (C.member y ∧ (⊥ : Label M.toHeadData) = ⊥) ∧ _
  tauto

section
variable [LinearOrder (Num V)] [OrderBot (Num V)]
omit [LinearOrder J] in
theorem lift_candidate (H : HeadData V) (C : Table (Old V) Unit L J)
    (T : Tails (Num V) (Old V)) (v : Num V → Old V) :
    (lifted H C).candidate T ⊥ v ↔ C.candidate T () v := by
  have lt (i j) (a : C.member (v i)) (b : C.member (v j)) :
      (lifted H C).key (v j) < (lifted H C).key (v i) ↔ C.key (v j) < C.key (v i) := by
    simp [lifted,a,b]
  constructor
  · rintro ⟨ad,m,l⟩
    exact ⟨ad,fun i => ⟨(m i).1,Subsingleton.elim _ _⟩,
      fun {i j} p => (lt i j (m i).1 (m j).1).mp (l p)⟩
  rintro ⟨ad,m,l⟩
  exact ⟨ad,fun i => ⟨(m i).1,rfl⟩,fun {i j} p => (lt i j (m i).1 (m j).1).mpr (l p)⟩
end

omit [LinearOrder J] in
/-- A constant family suffices for the existing selection theorem. Only
one output at zero is used, with no dependence on later events. -/
theorem ClosedGraph.pick (w : ClosedGraph V C) (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A) (p : Ranking M.toHeadData)
    (rank : Old V) (priority : ∀ x y, C.member x → C.member y →
      (Graph.Entry (part V) rank x y ↔ p.rank x ≤ p.rank y)) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ T : Tails (Num V) (Old V), T.admissible = Admissible M.toHeadData →
      (∃ v, C.candidate T () v) → ∃ u, Best C T p.rank () u := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) h
  rintro T adm ⟨v,cand⟩
  have t : Term {nat} (nat (V := V)) := .inl rfl
  let e : Events V (Num V) := ⟨nat,H.omega,numbers H,
    (Def.mem (Term.snd _ _) (t.fst nat)).neg.congr fun z => (show ¬z.2 < z.1 ↔ z.1 ≤ z.2 from not_lt)⟩
  have sheet := w.sheet H e
  obtain ⟨d,read,_,bad,_,step,done⟩ := sheet.column names h p ⊥ T adm
    ⟨v,(lift_candidate H C T v).mpr cand⟩
  have mem (i) : C.member (d i) := by
    obtain ⟨z,q,a⟩ := bad i
    rw [← a]; exact (q.2.1 _).1
  obtain ⟨g,r⟩ := (bad_edges M names h sheet ⊥ (w.localEdge M) T adm).restrict w.domain
  obtain ⟨f,m⟩ := filter_min H g rank
  have ad : Admissible H d := by
    apply of_edges names h read f
    intro i y
    have edge := (r _ _).mpr ⟨(w.inside _).mpr (mem i),(w.inside _).mpr (mem _),(step i).1⟩
    rw [m]
    constructor
    · rintro ⟨a,b⟩
      obtain ⟨_,my,s⟩ := (r _ _).mp a
      exact p.injective (le_antisymm ((step i).2 y s)
        ((priority y _ ((w.inside _).mp my) (mem _)).mp (b _ edge)))
    rintro rfl
    refine ⟨edge,fun z a => ?_⟩
    obtain ⟨_,mz,s⟩ := (r _ _).mp a
    exact (priority _ z (mem _) ((w.inside _).mp mz)).mpr ((step i).2 z s)
  have b := done ad
  have ok := (lift_candidate H C T _).mp b.valid
  refine ⟨_,ok,?_⟩
  rintro i x ⟨y,a,rfl⟩ below
  refine b.min i _ ⟨y,(lift_candidate H C T y).mpr a,rfl⟩ ?_
  intro j l
  exact (lifted_lt H C _ _).mpr (.inr ⟨(ok.2.1 j).1,(a.2.1 ⊥).1,below j l⟩)

/-- The physical input for a *single* old column. It makes no reference to
any bad closed column, any open record or any event of the later table. -/
structure Input (H : HeadData V) (D : Decoder n) (d : Num V → Num V)
    (C : Table (Old V) Unit L J) (p : Ranking H) where
  allRoots : Addresses H d C.member
  less : OnClosed V C.member (fun x y => C.key y < C.key x)
  order : OnClosed V C.member (fun x y => p.rank x ≤ p.rank y)
  size : ∀ x y, p.rank x ≤ p.rank y → C.size x ≤ C.size y
  forest : Forest H D d C
  cover : letI := numOrder H; ∀ i j, j < forest.len i → C.member (forest.kid i j)

variable {D : Decoder n} {d : Num V → Num V} {p : Ranking M.toHeadData}

/-- First obtain an actual old optimal closed column. For that fixed column,
any physical zero-issuance table with the local laws has a bad zero fibre.
No later event, choice rule or limit hypothesis occurs in the construction. -/
theorem first_bad (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (mix : NatPlus.Mixed M.toHeadData A)
    (ad : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d))
    (desc : letI := numOrder M.toHeadData; ∀ i j, i < j → D.lower (Tests V) (d j) (d i))
    (w : Input M.toHeadData D d C p) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∃ (T : Tails (Num V) (Old V)) (u : Num V → Old V), T.admissible = Admissible M.toHeadData ∧
      T.shift = (PA.numbers A).plus ∧ Best C T p.rank () u ∧
      ∀ {K S : Type} [LinearOrder K] (F : Fibre M.toHeadData K S),
        Children M.toHeadData C F u → ∃ v, Admissible M.toHeadData v ∧
          (∀ i, F.member (v i) ∧ F.name (v i) = ↑(zero M.toHeadData)) ∧ StrictAnti (F.key ∘ v) := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  obtain ⟨T,adm,shift⟩ := R5WLogic.old_tails names h mix
  obtain ⟨z,cand,_⟩ := initial_closed names h ad desc w.forest w.cover T adm
  obtain ⟨⟨G⟩,r,q⟩ := w.allRoots.compile (C := C) ad w.less p w.order
  obtain ⟨u,best⟩ := G.pick names h p r q T adm ⟨z,cand⟩
  refine ⟨T,u,adm,shift,best,?_⟩
  intro K S _ F B
  obtain ⟨v,ok,_⟩ := zero_pool names h B T adm best.valid (best.selected w.size)
  exact ⟨v,by rw [← adm]; exact ok.1,ok.2⟩

/-- Unchanged downstream inputs for the same table and the same closed pool.
The zero issuance is not a positive retained request. -/
structure Later (H : HeadData V) (C : Table (Old V) Unit L J) (u : Num V → Old V)
    (A : Raw (Tests V)) (h : letI := numOrder H; KeyDecode.Numbers A)
    (E K S : Type) [LinearOrder E] [LinearOrder K] [LinearOrder S] where
  events : Events V E
  table : E → Fibre H K S
  first : E
  last : E
  children : Children H C (table first) u
  carrier : Carrier table
  slots : Slots H
  beta : E → Label H
  stamp : Stamped events
  issue : Register events carrier slots beta
  cuts : Cursors H table
  priority : Ranking H
  names : FirstNames H events beta
  bottom : ∀ e, first ≤ e
  top : ∀ e, e ≤ last
  spent : ∀ r, (table last).member r → (table last).name r = ⊥
  move : ∀ u t, u < t → (∀ g, g < t → g ≤ u) → Shift (table u) (table t) (beta u)
  fields : letI := numOrder H
    letI := numBot (H := H) h
    ∀ T : Tails (Num V) (Old V), T.admissible = Admissible H → T.shift = (PA.numbers A).plus →
      (∃ d, Initial events carrier beta T priority d ∧ ClosedAtLimits H d) ∧
      (∀ a, (∀ e, issue.kept a e) → ∃ q : Local events carrier beta T priority a,
        ClosedAtLimits H q.out) ∧ R5WRead.Bodies issue T C first last

/-- Type parameters can depend on the actual model and source column. -/
def Realized (H : HeadData V) (D : Decoder n) (d : Num V → Num V)
    (A : Raw (Tests V)) (h : letI := numOrder H; KeyDecode.Numbers A) : Prop :=
  letI := numOrder H
  letI := numBot (H := H) h
  ∃ (L J : Type) (_ : LinearOrder L) (_ : LinearOrder J) (C : Table (Old V) Unit L J)
    (p : Ranking H), Nonempty (Input H D d C p) ∧
    ∀ T : Tails (Num V) (Old V), T.admissible = Admissible H → T.shift = (PA.numbers A).plus →
    ∀ u, Best C T p.rank () u → ∃ (E K S : Type) (_ : LinearOrder E) (_ : LinearOrder K)
      (_ : LinearOrder S), Nonempty (Later H C u A h E K S)

/-- Only old word graphs with a history witness at each internal index must
be interpreted. Later hypotheses are those of `R5WRead.noSeed`. -/
theorem safe (lin : D.Linear)
    (build : ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true k V),
      BareRun.Named M.toHeadData → letI := numOrder M.toHeadData
      ∀ d : Num V → Num V, Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d) →
        (∀ i, D.vertex (Tests V) (d i)) → (∀ i j, i < j → D.lower (Tests V) (d j) (d i)) →
        ∃ (A : Raw (Tests V)) (h : KeyDecode.Numbers A), NatPlus.Mixed M.toHeadData A ∧
          Realized M.toHeadData D d A h) : D.SafeWords k := by
  apply (safe_iff_old lin).mpr
  intro U V M names
  letI := numOrder M.toHeadData
  rintro ⟨d,ad,vert,l⟩
  obtain ⟨A,h,mix,real⟩ := build V M names d ad vert l
  letI := numBot (H := M.toHeadData) h
  obtain ⟨L,J,_,_,C,p,⟨w⟩,after⟩ := real
  obtain ⟨T,u,adm,shift,best,seed⟩ := first_bad names h mix ad l w
  obtain ⟨E,K,S,_,_,_,⟨b⟩⟩ := after T adm shift u best
  obtain ⟨v,av,mem,fall⟩ := seed (b.table b.first) b.children
  exact R5WRead.noSeed M names h mix b.stamp b.issue b.cuts b.priority b.names b.first b.last
    b.bottom b.top b.spent b.move C b.fields ⟨_,v,av,mem,fall⟩

#print axioms ClosedGraph.pick
#print axioms first_bad
#print axioms safe
end R5WSeed
