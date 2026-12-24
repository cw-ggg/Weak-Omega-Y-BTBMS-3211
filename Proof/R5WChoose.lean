import R5WChooseTrace

/-! Bounded merge of actually reachable records. Build the two original
selection interfaces from input tests, the intersection and the physical laws. -/
set_option autoImplicit false
namespace R5WChoose
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder E] {C : Events V E} [LinearOrder K]
  {T : E → Fibre H K S} {β : E → Label H} {A : Raw (Tests V)}
variable {ex : Bool} {i : ℕ} {M : Thin.Model ex i V}

section
variable [LinearOrder (Num V)] [OrderBot (Num V)]
  (D : Tails (Num V) (Old V)) (p : Ranking H) (A : Raw (Tests V))

def Taken (T : E → Fibre H K S) (β : E → Label H) (kept : O H → E → Prop) (e : E) (y : Old V) :=
  Occurs D p A (T e) (β e) y ∨ ∃ a, kept a e ∧ Occurs D p A (T e) ↑a y
end

/-- Finite certificates for the bit in the current cell. -/
theorem occurs_def (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (w : Sheet C T β) (p : Ranking H) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
    Def V (up {C.code} old) (fun z => Occurs D p A (T z.1) (β z.1) z.2) := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  have t : Term {C.code} C.code := .inl rfl
  have r := w.low h p (e := fun z : (E × Old V) × Num V => z.1.1)
    ((t.fst old).fst nat) D adm
  exact (Rule.low r names h (i := Prod.snd) (y := fun z => z.1.2)
    (Term.snd _ _) ((Term.snd _ _).fst _)).ex (numbers H)

theorem hit_bad (h : letI := numOrder H; KeyDecode.Numbers A)
    (p : Ranking H) (B : Fibre H K S) (a : Label H) (y : Old V) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), Occurs D p A B a y → B.bad D a y := by
  letI := numOrder H
  letI := numBot (H := H) h
  rintro D ⟨n,_,q,b⟩
  rcases h.pred n with rfl|⟨j,rfl⟩
  · exact ((q _ _ b).1 rfl).1
  obtain ⟨_,_,step⟩ := (q _ _ b).2 _ rfl
  exact step.1.1

/-- The carrier is the union of finite hits. Only the recurrence of the
preselection sets at noninitial events is required. -/
theorem merge (h : letI := numOrder H; KeyDecode.Numbers A)
    (p : Ranking H) (T : E → Fibre H K S) (β : E → Label H) (kept : O H → E → Prop) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ D, (∀ e, Nonempty (Set.Iio e) → ∀ r, (T e).member r ↔
      ∀ g, g < e → Taken D p A T β kept g r) →
    ∃ c : Carrier T, c.chosen = Taken D p A T β kept := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D inter
  refine ⟨⟨Taken D p A T β kept,?_,fun e r m g l => (inter e ⟨⟨g,l⟩⟩ r).mp m g l,
    fun e ne r => (inter e ne r).mpr⟩,rfl⟩
  intro e y m
  have inside (a) (b : Occurs D p A (T e) a y) : (T e).member y := by
    obtain ⟨v,q,rfl⟩ := hit_bad h p _ _ _ D b
    exact (q.2.1 _).1
  exact m.elim (inside _) fun ⟨_,_,b⟩ => inside _ b

/-- Local coding is required only at a name whose fibre has a candidate.
Neither the good part nor any badness or minimization predicate is input. -/
structure Traces (M : Thin.Model ex i V) (T : E → Fibre M.toHeadData K S)
    (p : Ranking M.toHeadData) : Prop where
  priority : OnSquares M (fun x y => p.rank x ≤ p.rank y)
  edges : letI := numOrder M.toHeadData
    ∀ e a, (∃ d, Admissible M.toHeadData d ∧
      (∀ n, (T e).member (d n) ∧ (T e).name (d n) = a) ∧ StrictAnti ((T e).key ∘ d)) →
    OnSquares M (Edge (T e) a)

variable {T' : E → Fibre M.toHeadData K S} {p : Ranking M.toHeadData}

theorem choose (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    {β : E → Label M.toHeadData} (w : Sheet C T' β) (s : Traces M T' p) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible M.toHeadData →
    ∃ d, Readable C d ∧ ∀ e, (∃ v, (T' e).candidate D (β e) v) →
      Best (T' e) D p.rank (β e) (d e) ∧
      (∀ n y, (greedy D p (T' e) (β e)).Reach M.toHeadData A n y ↔ d e n = y) := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  intro D adm
  obtain ⟨d,read,q⟩ := w.schedule names h p D adm
  refine ⟨d,read,fun e b => ?_⟩
  obtain ⟨f,_,step,k⟩ := q e b
  obtain ⟨v,c⟩ := b
  have edge := s.edges e (β e) ⟨v,by rw [← adm]; exact c.1,c.2⟩
  have u : Eval V {nat} old (d e) := read.read (g := fun _ => e) (n := id) (Term.const _) (.inl rfl)
  exact ⟨k (compress names h p (bad_edges M names h w e edge D adm) s.priority u step),f⟩

/-- Compute the names and the column before imposing intersection and
retention constraints. The initial column is independent of retention. -/
theorem prepare (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (w : TableData C T') (s : Traces M T' p) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible M.toHeadData →
    ∃ β d, Nonempty (FirstNames M.toHeadData C β) ∧ Sheet C T' β ∧ Readable C d ∧
      (∀ e, (∃ a v, (T' e).candidate D a v) → (T' e).leastBad D (β e)) ∧
      (∀ (kept : O M.toHeadData → E → Prop) (c : Carrier T'),
        c.chosen = Taken D p A T' β kept → Initial C c β D p d) := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  intro D adm
  obtain ⟨β,b,q,bit,least⟩ := w.first h D adm
  obtain ⟨d,read,opt⟩ := choose names h q s D adm
  refine ⟨β,d,b,q,read,least,fun kept c eq => ⟨read,bit,fun e ok => ?_⟩⟩
  have low := least e ok
  obtain ⟨_,v,k,_⟩ := low.1
  obtain ⟨best,r⟩ := opt e ⟨v,k⟩
  refine ⟨low,best,fun n => ?_⟩
  rw [eq]
  exact .inl ⟨n,(r _ _).mpr rfl⟩

variable [LinearOrder S]

/-- Every hit supplies the exact size replacement property used for a sender. -/
theorem selected (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (w : TableData C T') (s : Traces M T' p)
    (size : ∀ e x y, p.rank x ≤ p.rank y → (T' e).size x ≤ (T' e).size y) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible M.toHeadData →
    ∀ β kept e y, Taken D p A T' β kept e y → (T' e).selected D y := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  intro D adm β kept e y hit
  have one (a) (b : Occurs D p A (T' e) a y) : (T' e).selected D y := by
    obtain ⟨v,q,_⟩ := hit_bad h p _ _ _ D b
    obtain ⟨d,_,opt⟩ := choose names h (Sheet.fixed (w.pool a)) s D adm
    obtain ⟨best,r⟩ := opt e ⟨v,q⟩
    obtain ⟨n,f⟩ := b
    rw [← (r n y).mp f]
    exact best.selected (size e) n
  exact hit.elim (one _) fun ⟨_,_,b⟩ => one _ b

/-- Only physical changes and sender comparisons remain as local input.
The sender may be specified by the same carrier bit as every other record. -/
theorem retainedColumn (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (w : TableData C T') (s : Traces M T' p)
    (size : ∀ e x y, p.rank x ≤ p.rank y → (T' e).size x ≤ (T' e).size y)
    {β : E → Label M.toHeadData} {kept : O M.toHeadData → E → Prop} (a : O M.toHeadData)
    (active : ∀ e, kept a e)
    (change : ∀ u e, u < e → (∀ g, g < e → g ≤ u) → Shift (T' u) (T' e) ↑a) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible M.toHeadData →
    ∀ c : Carrier T', c.chosen = Taken D p A T' β kept →
    (∀ u e, u < e → (∀ g, g < e → g ≤ u) → ∀ r, c.chosen u r →
      (T' u).name r = ↑a → β e ≤ (T' e).name r → (T' e).name r < ↑a →
      ∃ z, c.chosen e z ∧ (T' e).name z = (T' e).name r ∧
        (T' e).key r < (T' e).key z ∧ (T' e).size r < (T' e).size z) →
    Nonempty (Local C c β D p a) := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  intro D adm c eq send
  obtain ⟨d,read,opt⟩ := choose names h (Sheet.fixed (w.pool ↑a)) s D adm
  refine ⟨w.pool ↑a,d,read,fun e b => (opt e b).1,?_,change,?_⟩
  · intro e best n
    rw [eq]
    exact .inr ⟨a,active e,n,((opt e ⟨_,best.valid⟩).2 n _).mpr rfl⟩
  intro u e lt prev r m q b l
  obtain ⟨z,picked,rest⟩ := send u e lt prev r m q b l
  rw [eq] at picked
  exact ⟨z,selected names h w s size D adm _ _ _ _ picked,rest⟩

#print axioms occurs_def
#print axioms merge
#print axioms choose
#print axioms prepare
#print axioms selected
#print axioms retainedColumn
end R5WChoose
