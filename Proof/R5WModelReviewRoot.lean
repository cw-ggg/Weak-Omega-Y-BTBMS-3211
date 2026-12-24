import R5WModelReviewModel

/-! No second comparison oracle for the exterior rows. -/
set_option autoImplicit false
namespace R5WModelReview
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Formula Function
open R4Forest R5WCode R5WSeed R5WDescent R5WRead
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U L J : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder L] [LinearOrder J] {m n : ℕ} {A : Raw (Tests V)}
  {Z : Table (Old V) Unit L J} {p : Ranking H}

omit [LinearOrder J] in
theorem equal_keys (G : ClosedGraph V Z) : Nonempty (OnClosed V Z.member (fun x y => Z.key x = Z.key y)) := by
  let q := Formula.and (.neg (Graph.entry 7 0 5)) (.neg (Graph.entry 7 5 0))
  have m : Matrix false q := .both (.neg (Pure.entry_matrix _ _ _)) (.neg (Pure.entry_matrix _ _ _))
  have fr (i) (a : q.free false i) : i = 0 ∨ i = 5 ∨ 7 ≤ i := by
    have f := Pure.entry_slots 7 0 5 i
    have g := Pure.entry_slots 7 5 0 i
    simp only [q,free] at a
    grind
  let same := fun x y => ¬Graph.Entry (part V) G.relation x y ∧ ¬Graph.Entry (part V) G.relation y x
  refine ⟨same,⟨q,m,fr,fun _ => G.relation,?_⟩,?_⟩
  · intro σ h
    simp only [q,Real,Graph.entry_real,h 7 le_rfl,same]
  intro x y a b
  simp only [same,G.edge,a,b,true_and,not_lt]
  exact le_antisymm_iff.symm

/-- A single old domain and two comparisons on it suffice. They can be
obtained from addresses via Addresses.compile. -/
structure Roots (H : HeadData V) (D : Decoder m) (d : Num V → Num V)
    (Z : Table (Old V) Unit L J) (p : Ranking H) where
  graph : ClosedGraph V Z
  rank : Old V
  order : ∀ x y, Z.member x → Z.member y → (Graph.Entry (part V) rank x y ↔ p.rank x ≤ p.rank y)
  size : ∀ x y, Z.member x → Z.member y → p.rank x ≤ p.rank y → Z.size x ≤ Z.size y
  row : Num V → Old V
  len : Num V → Num V
  kid : Num V → Num V → Old V
  query : Old V → Old V → Prop
  form : Rule V query
  read : ∀ i y, query (OldInduction.old H (d i)) y ↔ row i = y
  dom : ∀ i, Graph.OnDomain (part V) (row i) (OldInduction.old H (len i))
  cell : letI := numOrder H; ∀ i j, j < len i → At H (row i) j (kid i j)
  cover : letI := numOrder H; ∀ i j, j < len i → Z.member (kid i j)
  weak : letI := numOrder H; ∀ i a b, a ≤ b → b < len i → Z.key (kid i b) ≤ Z.key (kid i a)
  diff : letI := numOrder H; ∀ i j, i < j → D.lower (Tests V) (d j) (d i) →
    ∃ k, k < len i ∧ (∀ a, a < k → a < len i ∧ a < len j ∧ Z.key (kid i a) = Z.key (kid j a)) ∧
      (k < len j → Z.key (kid j k) < Z.key (kid i k))

variable {D : Decoder m} {d : Num V → Num V} {M : Thin.Model true n V}

theorem Roots.choose {p : Ranking M.toHeadData} (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (w : Roots M.toHeadData D d Z p)
    (old : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d))
    (lt : letI := numOrder M.toHeadData; ∀ i j, i < j → D.lower (Tests V) (d j) (d i)) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ T : Tails (Num V) (Old V), T.admissible = Admissible M.toHeadData →
      ∃ u, Best Z T p.rank () u ∧ ∀ i, Z.selected T (u i) := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  intro T adm
  obtain ⟨same⟩ := equal_keys w.graph
  obtain ⟨R,_,len,kid,key⟩ := makeRows (r := w.row) old w.form w.read w.len w.kid Z.key
    w.dom w.cell same.form (fun i j k a b => same.read _ _ (w.cover i k a) (w.cover j k b))
  have weak : R.Weak := by
    unfold Rows.Weak Rows.val
    rw [len,kid,key]
    exact w.weak
  have diff (i j) (l : i < j) : R.Earlier j i := by
    unfold Rows.Earlier Rows.Match Rows.val
    rw [len,kid,key]
    exact w.diff i j l (lt i j l)
  obtain ⟨v,a,b,o⟩ := R.extract names h weak diff
  rw [key] at b
  rw [len,kid] at o
  have mem (i) : Z.member (v i) := by
    obtain ⟨j,k,l,e⟩ := o i
    exact e ▸ w.cover _ _ l
  obtain ⟨u,best⟩ := w.graph.pick names h p w.rank w.order T adm
    ⟨v,by rw [adm]; exact a,fun i => ⟨mem i,Subsingleton.elim _ _⟩,b⟩
  refine ⟨u,best,fun i => ⟨u,i,?_,rfl,?_⟩⟩
  · rw [(best.valid.2.1 i).2]; exact best.valid
  rw [(best.valid.2.1 i).2]
  rintro y ⟨v,c,rfl⟩ prior
  exact w.size _ _ (best.valid.2.1 i).1 (c.2.1 _).1 (best.min _ _ ⟨_,c,rfl⟩ prior)
end R5WModelReview
