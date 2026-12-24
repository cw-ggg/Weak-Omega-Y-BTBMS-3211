import R5WSeedOld
import R5WReadHead

/-! Two applications of the internal weakly decreasing row lemma. -/
set_option autoImplicit false
namespace R5WSeed
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HeadClock R4Forest R5WDescent R5WCode R5WRead
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U K L J S : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {A : Raw (Tests V)}
  [LinearOrder K] [LinearOrder L] [LinearOrder J] [LinearOrder S]
  {C : Table (Old V) Unit L J} {F : Fibre H K S} {u : Num V → Old V}

/-- The two rules allow old parameters, including the old source graph.
Comparisons are only required for actual cells at a common position. -/
structure Blocks (H : HeadData V) (u : Num V → Old V) (key : Old V → K)
    (lt : Num V → Num V → Prop) where
  row : Num V → Old V
  len : Num V → Num V
  kid : Num V → Num V → Old V
  graph : Old V → Old V → Prop
  form : Rule V graph
  read : ∀ n y, graph (u n) y ↔ row n = y
  dom : ∀ n, Graph.OnDomain (part V) (row n) (OldInduction.old H (len n))
  cell : letI := numOrder H; ∀ n j, j < len n → At H (row n) j (kid n j)
  same : Old V → Old V → Prop
  test : Rule V same
  eq : letI := numOrder H; ∀ n m j, j < len n → j < len m →
    (same (kid n j) (kid m j) ↔ key (kid n j) = key (kid m j))
  weak : letI := numOrder H; ∀ n i j, i ≤ j → j < len n → key (kid n j) ≤ key (kid n i)
  firstDiff : letI := numOrder H; ∀ n m, lt m n →
    ∃ i, i < len n ∧ (∀ j, j < i → j < len n ∧ j < len m ∧ key (kid n j) = key (kid m j)) ∧
      (i < len m → key (kid m i) < key (kid n i))

theorem Blocks.extract {key : Old V → K} {lt : Num V → Num V → Prop}
    (B : Blocks H u key lt) (names : BareRun.Named H)
    (h : letI := numOrder H; KeyDecode.Numbers A) (ad : Admissible H u)
    (desc : letI := numOrder H; ∀ n m, n < m → lt m n) :
    letI := numOrder H
    ∃ v, Admissible H v ∧ StrictAnti (key ∘ v) ∧ ∀ i, ∃ n j, j < B.len n ∧ B.kid n j = v i := by
  letI := numOrder H
  obtain ⟨R,_,l,k,w⟩ := makeRows ad B.form B.read B.len B.kid key B.dom B.cell B.test B.eq
  have weak : R.Weak := by
    unfold Rows.Weak Rows.val
    rw [l,k,w]
    exact B.weak
  have fall (n m) (e : n < m) : R.Earlier m n := by
    unfold Rows.Earlier Rows.Match Rows.val
    rw [l,k,w]
    exact B.firstDiff n m (desc n m e)
  have t := R.extract names h weak fall
  rwa [l,k,w] at t

variable {n : ℕ} {D : Decoder n} {d : Num V → Num V}

/-- Each row lists the exterior empty-root blocks of one word. -/
abbrev Forest (H : HeadData V) (D : Decoder n) (d : Num V → Num V)
    (C : Table (Old V) Unit L J) := Blocks H (OldInduction.old H ∘ d) C.key
      (fun i j => D.lower (Tests V) (d i) (d j))

omit [LinearOrder J] in
theorem initial_closed (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (ad : Admissible H (OldInduction.old H ∘ d))
    (desc : letI := numOrder H; ∀ i j, i < j → D.lower (Tests V) (d j) (d i))
    (B : Forest H D d C)
    (cover : letI := numOrder H; ∀ i j, j < B.len i → C.member (B.kid i j)) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ T : Tails (Num V) (Old V), T.admissible = Admissible H →
    ∃ v, C.candidate T () v ∧ ∀ k, ∃ i j, At H (B.row i) j (v k) := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro T adm
  obtain ⟨v,a,l,r⟩ := B.extract names h ad desc
  refine ⟨v,⟨by rw [adm]; exact a,fun k => ?_,l⟩,fun k => ?_⟩
  · obtain ⟨i,j,e,t⟩ := r k
    exact ⟨t ▸ cover i j e,Subsingleton.elim _ _⟩
  obtain ⟨i,j,e,t⟩ := r k
  exact ⟨i,j,t ▸ B.cell i j e⟩

/-- Closed children precede both open shapes. In the latter, the first
bare head followed by the same parent precedes a head with positive height. -/
def childKey (C : Table (Old V) Unit L J) (F : Fibre H K S)
    (exit : Old V → Option (Old V)) (flag : Old V → Bool) (x : Old V) : Lex (L ⊕ Lex (Bool × K)) :=
  match exit x with
  | none => toLex (.inl (C.key x))
  | some _ => toLex (.inr (toLex (flag x,F.key x)))

/-- For a closed mother the one-empty ancestor chain stops at the mother.
`uses` refers to early references in the entire remaining block, after cutting.
Only the actually selected mothers are queried in the issuing table. -/
structure Children (H : HeadData V) (C : Table (Old V) Unit L J) (F : Fibre H K S)
    (u : Num V → Old V) where
  exit : Old V → Option (Old V)
  flag : Old V → Bool
  uses : Old V → Old V → Prop
  body : Blocks H u (childKey C F exit flag) (fun i j => C.key (u i) < C.key (u j))
  closed : letI := numOrder H; ∀ i j, j < body.len i → let x := body.kid i j
    exit x = none → C.member x ∧ C.key x < C.key (u i) ∧ C.size x < C.size (u i)
  live : letI := numOrder H; ∀ i j, j < body.len i → ∀ z, exit (body.kid i j) = some z →
    uses (body.kid i j) z
  support : letI := numOrder H; ∀ i j, j < body.len i → ∀ z, uses (body.kid i j) z → z = u i
  enroll : letI := numOrder H; ∀ i j, j < body.len i → let x := body.kid i j
    exit x = some (u i) → (∀ z, uses x z → z = u i) → F.member x ∧ F.name x = ↑(zero H)

omit [LinearOrder J] [LinearOrder S] in
theorem child_closed {exit : Old V → Option (Old V)} {flag : Old V → Bool} {x y : Old V}
    (l : childKey C F exit flag x < childKey C F exit flag y) (e : exit y = none) :
    exit x = none ∧ C.key x < C.key y := by
  cases a : exit x <;> simp [childKey,e,a] at l ⊢
  exact l

omit [LinearOrder J] [LinearOrder S] in
theorem child_open {exit : Old V → Option (Old V)} {flag : Old V → Bool} {x y : Old V}
    (l : childKey C F exit flag x < childKey C F exit flag y)
    (a : exit x ≠ none) (b : exit y ≠ none) :
    flag x < flag y ∨ flag x = flag y ∧ F.key x < F.key y := by
  obtain ⟨p,u⟩ := Option.ne_none_iff_exists'.mp a
  obtain ⟨q,v⟩ := Option.ne_none_iff_exists'.mp b
  simpa [childKey,u,v,Prod.Lex.lt_iff] using l

omit [LinearOrder S] in
theorem zero_pool (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (B : Children H C F u) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ T : Tails (Num V) (Old V), T.admissible = Admissible H →
      C.candidate T () u → (∀ i, C.selected T (u i)) →
      ∃ v, F.candidate T ↑(zero H) v ∧ ∀ k, ∃ i j, At H (B.body.row i) j (v k) ∧
        B.exit (v k) = some (u i) ∧ ∀ z, B.uses (v k) z → z = u i := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro T adm cand sel
  obtain ⟨v,av,lt,use⟩ := B.body.extract names h (by rw [← adm]; exact cand.1)
    (fun _ _ l => cand.2.2 l)
  have tail (i) : T.admissible (v ∘ T.shift i) := T.closed (by rw [adm]; exact av) i
  have ge (i j) : i ≤ T.shift i j := (T.first i).symm.le.trans ((T.mono i).monotone bot_le)
  have live (i) : B.exit (v i) ≠ none := by
    intro e
    have closed (j) (a : i ≤ j) : B.exit (v j) = none := by
      rcases a.eq_or_lt with rfl|l
      · exact e
      exact (child_closed (lt l) e).1
    have mem (j) (a : i ≤ j) : C.member (v j) := by
      obtain ⟨n,k,b,w⟩ := use j
      rw [← w]
      exact (B.closed n k b (by rw [w]; exact closed j a)).1
    obtain ⟨n,k,b,w⟩ := use i
    have pay := B.closed n k b
    dsimp only at pay
    rw [w] at pay
    obtain ⟨_,p,q⟩ := pay e
    apply C.replacement T (sel n) p q
    exact ⟨v ∘ T.shift i,⟨tail i,fun j => ⟨mem _ (ge i j),Subsingleton.elim _ _⟩,
      fun {j _} l => (child_closed (lt (T.mono i l)) (closed _ (ge i j))).2⟩,
      congrArg v (T.first i)⟩
  have pair {i j : Num V} (l : i < j) := child_open (lt l) (live j) (live i)
  have fixed : ∃ i, ∀ j, i ≤ j → B.flag (v j) = B.flag (v i) := by
    by_cases a : ∃ i, B.flag (v i) = false
    · obtain ⟨i,e⟩ := a
      refine ⟨i,fun j l => ?_⟩
      rcases l.eq_or_lt with rfl|w
      · rfl
      exact ((pair w).resolve_left (not_lt.mpr (e.le.trans (Bool.false_le _)))).1
    have yes (i) : B.flag (v i) = true := by
      cases e : B.flag (v i) with
      | false => exact (a ⟨_,e⟩).elim
      | true => rfl
    exact ⟨⊥,fun j _ => (yes j).trans (yes _).symm⟩
  obtain ⟨i,stable⟩ := fixed
  have loc (k) : ∃ n j, j < B.body.len n ∧ B.body.kid n j = v k ∧ B.exit (v k) = some (u n) := by
    obtain ⟨n,j,b,e⟩ := use k
    obtain ⟨z,p⟩ := Option.ne_none_iff_exists'.mp (live k)
    have t := B.support n j b z (B.live n j b z (by rw [e]; exact p))
    exact ⟨n,j,b,e,t ▸ p⟩
  refine ⟨v ∘ T.shift i,⟨tail i,fun k => ?_,?_⟩,fun k => ?_⟩
  · obtain ⟨n,j,b,e,l⟩ := loc (T.shift i k)
    rw [comp_apply,← e]
    exact B.enroll n j b (by rw [e]; exact l) (B.support n j b)
  · intro j k l
    exact ((pair (T.mono i l)).resolve_left
      ((stable _ (ge i k)).trans (stable _ (ge i j)).symm).not_lt).2
  obtain ⟨n,j,b,e,l⟩ := loc (T.shift i k)
  exact ⟨n,j,by rw [comp_apply,← e]; exact B.body.cell n j b,l,fun z a => B.support n j b z (by rw [e]; exact a)⟩

#print axioms initial_closed
#print axioms zero_pool
end R5WSeed
