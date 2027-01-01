import R5ZHZYLPrice
/-! 从前表的实付出现中选唯一来源票，构造实际子项行。改写 R5WReselectRows。 -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5ZHZYL.Front
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WFreeze R5WGoodPart R5WArrivals R5WLetterRows
open Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n ℓ : ℕ} {D : R5WCode.Decoder n}
  {U Y A B C : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  [LinearOrder A] [LinearOrder B] [LinearOrder C]
  {R : RawModel (Tests V)} {M : Bare.Ground V}
  {rows : R5WChart.Rows M.toHeadData} {P : R5WKeys.Parts M.toHeadData A B}
  {F : R5WPrices.Alphabet A C}
local notation "H₀" => M.toHeadData

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem allObj {Γ : Set (Y → U)} (t : Boxes M ℓ Γ) {p : Y → Old V → Prop}
    (h : ∀ {Z : Type} {Δ : Set (Z → U)}, Boxes M ℓ Δ → ∀ π : Z → Y, Ren Δ Γ π →
      ∀ y : Z → Old V, Var Δ (old ∘ y) → Test H₀ Δ (fun z => p (π z) (y z))) :
    Test H₀ Γ (fun z => ∀ y, p z y) :=
  (h (t.extend (objects _)) Prod.fst (fun f m => .inr ⟨⟨f,m⟩,rfl⟩) Prod.snd
    (Var.snd _ _)).all t.collect (objects _)

structure Source (M : Bare.Ground V) (ℓ : ℕ) (R : RawModel (Tests V)) (D : R5WCode.Decoder n)
    {rows : R5WChart.Rows M.toHeadData} {P : R5WKeys.Parts M.toHeadData A B}
    {F : R5WPrices.Alphabet A C} (a : R5WPrices.Audit R D P F rows) where
  gl : Bare.Global M.toHeadData (ℓ+2)
  active : ActiveTest rows
  len : ∀ z : rows.Occ, z.val.2 < R5WKeys.lengthAt R M.toHeadData z.val.1
  slots : ∀ z : rows.Occ, Slots R M.toHeadData z.val.1
  source : ∀ z : rows.Occ, ∀ t, t < R5WKeys.lengthAt R M.toHeadData z.val.1 →
    ∃ v, Frame R (mother M.toHeadData R z.val.1) t v

variable (a₀ : R5WPrices.Audit R D P F rows) (letters : R5WPrices.Letters P F)
  (i : Fin (n+1)) (X : Source M ℓ R D a₀)
structure Data where
  row : C → Old V
  len : C → Num V
  kid : C → Num V → Old V
  read : R5WArrivals.Test M.toHeadData (up {old} old)
    (fun z => ∃ c, Used a₀ i c ∧ letters.code c = z.1 ∧ row c = z.2)
  dom : ∀ c, Used a₀ i c → Graph.OnDomain (part V) (row c) (OldInduction.old M.toHeadData (len c))
  atKid : ∀ c, Used a₀ i c → ∀ j, smallLt M.toHeadData j (len c) → R5WDescent.At M.toHeadData (row c) j (kid c j)
abbrev finger (r : Old V) (k j : Num V) := R5WPrices.index R D H₀ r (R.S k) (place a₀ i r k j)
abbrev dataAt (r : Old V) (k j v : Num V) :=
  input R (mother H₀ R r) (finger a₀ i r k j) v (num H₀ (n-i.val))

def Candidate (a s : Old V) := ∃ z : rows.Occ, ∃ j v,
    R5WPrices.Letter letters (a₀.tails z i j) a ∧
    Frame R (mother H₀ R z.val.1) (finger a₀ i z.val.1 z.val.2 j) v ∧
    ticket H₀ z.val.1 (dataAt a₀ i z.val.1 z.val.2 j v) = s

include X
theorem physical (z : rows.Occ) {j : Num V} {c : C} (a : a₀.tails z i j = ↑c) :
    let t := finger a₀ i z.val.1 z.val.2 j
    t < R5WKeys.lengthAt R H₀ z.val.1 ∧
    R5WPrices.keep R D (R5WPrices.col R H₀ z.val.1) (R.S z.val.2) t ∧
    P.height z.val.1 t ∈ Set.Ico (F.cap (n-i.val)) (F.cap (n-i.val+1)) ∧
    F.strip (n-i.val) (P.height z.val.1 t) = c := by
  have hi := upper a₀ i z j
  have lo := (live_iff a₀ i z j).mp (by rw [a];exact WithBot.coe_ne_bot)
  change F.extract (n-i.val) (rawAt a₀ i z.val.1 z.val.2 j) = ↑c at a
  rw [R5WPrices.Alphabet.extract,if_pos lo] at a
  simp only [R5WGoodPart.rawAt,R5WPrices.form] at lo hi a
  split at lo <;> rename_i l
  · rw [if_pos l] at hi a
    unfold R5WPrices.size at l
    have t := (R5WPrices.pos R D l).choose_spec
    have bound := X.len z
    refine ⟨?_,?_,⟨WithBot.coe_le_coe.mp lo,WithBot.coe_lt_coe.mp hi⟩,WithBot.coe_eq_coe.mp a⟩
    · rw [finger,R5WPrices.index,dif_pos l]
      exact t.1.trans_le ((R5WBlocks.next R).mpr bound)
    rw [finger,R5WPrices.index,dif_pos l];exact t.2.1
  exact (WithBot.not_coe_le_bot _ lo).elim

theorem exists_candidate {c : C} (h : Used a₀ i c) : ∃ s, Candidate a₀ letters i (letters.code c) s := by
  obtain ⟨z,j,f⟩ := h
  obtain ⟨v,a⟩ := X.source z _ (physical a₀ i X z f).1
  exact ⟨_,z,j,v,⟨c,f,rfl⟩,a,rfl⟩

omit X in
def Located (B : Data a₀ letters i) := ∀ c, Used a₀ i c → ∃ z : rows.Occ, ∃ j v,
    a₀.tails z i j = ↑c ∧ Frame R (mother H₀ R z.val.1) (finger a₀ i z.val.1 z.val.2 j) v ∧
    let q := dataAt a₀ i z.val.1 z.val.2 j v
    B.len c = count R q ∧ ∀ k, k < count R q →
      Store R H₀ z.val.1 (R5WBranches.numeral H₀ (child R q k)) (B.kid c k)

omit X
variable {Γ : Set (Y → U)} {r a s : Y → Old V} {k j v : Y → Num V}

theorem finger_def (a : Term H₀ Γ (old ∘ r)) (b : Calc H₀ Γ k) (t : Calc H₀ Γ j) :
    Calc H₀ Γ (fun z => finger a₀ i (r z) (k z) (j z)) := by
  have x := R5WKeys.apply_test R a₀.names Raw.PR.id.succ b
  exact R5WPrices.index_def R D a₀.names a x (R5WKeys.sum_test R a₀.names
    (R5WPrices.offset_def R D a₀.names a₀.test (n-i.val) a x) t)

theorem position_def (h : Term H₀ Γ (old ∘ r)) (b : Calc H₀ Γ k) (t : Calc H₀ Γ j)
    (u : Term H₀ Γ (nat ∘ v)) (w : Term H₀ Γ (old ∘ s)) :
    Def H₀ Γ (fun z => Frame R (mother H₀ R (r z)) (finger a₀ i (r z) (k z) (j z)) (v z) ∧
      ticket H₀ (r z) (dataAt a₀ i (r z) (k z) (j z) (v z)) = s z) := by
  have p := R5WKeys.pair_test R a₀.names (R5WKeys.addr_test R a₀.names h) (finger_def a₀ i h b t)
  refine Def.and (p.bind (numbers H₀) (S := fun z => Frame R (R.left z.2) (R.right z.2) (v z.1)) ?_ |>.congr ?_) ?_
  · have e := Safe.test_def R a₀.names frame_pr (z := Prod.snd) (y := v ∘ Prod.fst)
      (Term.snd H₀ _ _) (u.fst _)
    simp only [R.left_pair,R.right_pair] at e; exact e
  · intro z; simp only [R5WLetterRows.mother,R.left_pair,R.right_pair]
  have q := R5WKeys.pair_test R a₀.names p (R5WKeys.pair_test R a₀.names (Eval.number H₀ (a := v) u)
    (Eval.constant H₀ (num H₀ (n-i.val))))
  refine q.useNum (S := fun z => ticket H₀ (r z.1) z.2 = s z.1) ?_
  exact (Safe.pair_old_def (H := H₀) (x := r ∘ Prod.fst) (y := OldInduction.old H₀ ∘ Prod.snd)
    (z := s ∘ Prod.fst) (w.fst _) (h.fst _) (Term.snd H₀ _ _)).congr fun _ => NameCode.pair_eq.symm

include X
theorem candidate_test :
    Test H₀ (up {old} old) (fun z => Candidate a₀ letters i z.1 z.2) := by
  let F := fun a s r k j v => rows.active r k ∧
    R5WPrices.Letter letters (R5WPrices.partAt a₀ (n-i.val) r k j) a ∧
    Frame R (mother H₀ R r) (finger a₀ i r k j) v ∧ ticket H₀ r (dataAt a₀ i r k j v) = s
  suffices f : Test H₀ (up {old} old) (fun z => ∃ r k j v, F z.1 z.2 r k j v) by
    refine f.congr ?_
    intro z
    constructor
    · rintro ⟨r,k,j,v,u,h⟩;exact ⟨⟨(r,k),u⟩,j,v,h⟩
    rintro ⟨x,j,v,h⟩;exact ⟨_,_,j,v,x.property,h⟩
  have a : Var {old} (old (V := V)) := rfl
  refine ((boxes X.gl a₀.names (objects H₀)).extend (objects H₀)).exObj ?_
  intro Y Γ c π m r h
  refine c.exNum ?_
  intro Z Δ f ρ l k b
  refine f.exNum ?_
  intro T Ψ g σ w j t
  refine g.exNum ?_
  intro L Θ _ τ u v d
  have e := w.trans u
  have p := l.trans e
  have q := m.trans p
  have x := p.var h
  have y := e.var b
  have co := Eval.number H₀ (a := k ∘ σ ∘ τ) (y.term H₀)
  have jj := Eval.number H₀ (a := j ∘ τ) ((u.var t).term H₀)
  refine (lift₂ (x := r ∘ ρ ∘ σ ∘ τ) (y := k ∘ σ ∘ τ) X.active x y).and ?_
  exact .ofDef ((R5WPrices.part_def a₀ letters (n-i.val) (x := r ∘ ρ ∘ σ ∘ τ)
    (y := Prod.fst ∘ π ∘ ρ ∘ σ ∘ τ) (x.term H₀) co jj ((q.var (a.fst _)).term H₀)).and
      (position_def a₀ i (r := r ∘ ρ ∘ σ ∘ τ) (s := Prod.snd ∘ π ∘ ρ ∘ σ ∘ τ) (v := v)
        (x.term H₀) co jj (d.term H₀) ((q.var (Var.snd _ _)).term H₀)))

omit X
variable (p₀ : Ranking M.toHeadData) (pr : Test M.toHeadData (up {old} old) (fun z => p₀.rank z.1 ≤ p₀.rank z.2))
def Canonical (a s : Old V) := Opt p₀ (Candidate a₀ letters i a) s

include X pr in
theorem canonical_test :
    Test H₀ (up {old} old) (fun z => Canonical a₀ letters i p₀ z.1 z.2) := by
  have a : Var {old} (old (V := V)) := rfl
  have f := candidate_test a₀ letters i X
  refine f.and (allObj ((boxes X.gl a₀.names (objects H₀)).extend (objects H₀)) ?_)
  intro T Θ _ π m y t
  exact (lift₂ (x := Prod.fst ∘ π) (y := y) f (m.var (a.fst _)) t).imp
    (lift₂ (x := Prod.snd ∘ π) (y := y) pr (m.var (Var.snd _ _)) t)

include X in
theorem canonical_unique {c : C} (h : Used a₀ i c) :
    ∃! s, Canonical a₀ letters i p₀ (letters.code c) s := by
  refine opt_unique p₀ ?_ (exists_candidate a₀ letters i X h)
  apply (candidate_test a₀ letters i X).read.comp (fun z => (letters.code c,z))
  rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
  · exact .inl rfl
  obtain rfl : j = old := hj
  exact BoundedDef.Term.const (letters.code c).val

def Reads (G : Grid R H₀) (a g : Old V) :=
  ∃ s, Canonical a₀ letters i p₀ a s ∧ R5WBodies.Written (Write R G) s g

include X pr in
theorem reads_test (G : Grid R H₀) :
    Test H₀ (up {old} old) (fun z => Reads a₀ letters i p₀ G z.1 z.2) := by
  have a : Var {old} (old (V := V)) := rfl
  refine ((boxes X.gl a₀.names (objects H₀)).extend (objects H₀)).exObj ?_
  intro T Θ _ π m s t
  exact (lift₂ (x := Prod.fst ∘ π) (y := s) (canonical_test a₀ letters i X p₀ pr) (m.var (a.fst _)) t).and
    (lift₂ (x := s) (y := Prod.snd ∘ π) (Test.ofDef (write_def R a₀.names G)) t (m.var (Var.snd _ _)))

theorem unique {a g g' : Old V} {G : Grid R H₀}
    (h : Reads a₀ letters i p₀ G a g) (l : Reads a₀ letters i p₀ G a g') : g = g' := by
  obtain ⟨s,p,f⟩ := h
  obtain ⟨t,q,b⟩ := l
  obtain rfl := p₀.injective (le_antisymm (p.2 t q.1) (q.2 s p.1))
  exact R5WBodies.written_unique H₀ f b

open R5WBranches (numeral)


include X in
theorem make (G : Grid R H₀) (c : C) :
    ∃ (g : Old V) (m : Num V) (kid : Num V → Old V), Used a₀ i c →
      Reads a₀ letters i p₀ G (letters.code c) g ∧ Graph.OnDomain (part V) g (numeral H₀ m) ∧
      (∀ j, smallLt H₀ j m → R5WDescent.At H₀ g j (kid j)) ∧
      ∃ z : rows.Occ, ∃ j v, a₀.tails z i j = ↑c ∧
        Frame R (mother H₀ R z.val.1) (finger a₀ i z.val.1 z.val.2 j) v ∧
        let q := dataAt a₀ i z.val.1 z.val.2 j v
        Canonical a₀ letters i p₀ (letters.code c) (ticket H₀ z.val.1 q) ∧ m = count R q ∧
        ∀ k, k < count R q → Store R H₀ z.val.1 (numeral H₀ (child R q k)) (kid k) := by
  by_cases h : Used a₀ i c
  case neg => exact ⟨letters.code c,R.zero,fun _ => letters.code c,fun a => (h a).elim⟩
  obtain ⟨s,can,_⟩ := canonical_unique a₀ letters i X p₀ h
  obtain ⟨z,j,v,⟨d,t,eq⟩,f,rfl⟩ := can.1
  obtain rfl := letters.inj eq
  let q := dataAt a₀ i z.val.1 z.val.2 j v
  obtain ⟨g,b,dom,a⟩ := build R a₀.names G (X.slots z) q
  have get (k) : ∃ y, k < count R q → R5WDescent.At H₀ g k y ∧
      Store R H₀ z.val.1 (numeral H₀ (child R q k)) y := by
    by_cases l : k < count R q
    · obtain ⟨y,u⟩ := a _ l; exact ⟨_,fun _ => u⟩
    exact ⟨g,fun e => (l e).elim⟩
  choose kid ok using get
  exact ⟨g,_,kid,fun _ => ⟨⟨_,can,b⟩,dom,fun k l => (ok k ((R5WKeys.num_order a₀.names _ _ R.less).mp l)).1,
    z,j,v,t,f,can,rfl,fun k l => (ok k l).2⟩⟩


include X pr in
theorem actual : ∃ B : Data a₀ letters i, Located a₀ letters i B ∧
    ∃ G : Grid R H₀, ∀ c, Used a₀ i c → Reads a₀ letters i p₀ G (letters.code c) (B.row c) := by
  obtain ⟨G⟩ := R5WBlocks.Scan.grid (H := H₀) scan width R a₀.names width_pr
  choose row len kid p using make a₀ letters i X p₀ G
  have r : Test H₀ (up {old} old)
      (fun z => ∃ c, Used a₀ i c ∧ letters.code c = z.1 ∧ row c = z.2) := by
    apply (reads_test a₀ letters i X p₀ pr G).congr
    rintro ⟨a,g⟩
    constructor
    · intro l
      obtain ⟨s,q,_⟩ := id l
      obtain ⟨z,j,_,⟨c,t,rfl⟩,_⟩ := q.1
      have u : Used a₀ i c := ⟨z,j,t⟩
      exact ⟨c,u,rfl,unique a₀ letters i p₀ (p c u).1 l⟩
    rintro ⟨c,u,rfl,rfl⟩;exact (p c u).1
  refine ⟨⟨row,len,kid,r,fun c u => (p c u).2.1,
    fun c u => (p c u).2.2.1⟩,?_,G,fun c u => (p c u).1⟩
  intro c u
  obtain ⟨z,j,v,t,f,_,b⟩ := (p c u).2.2.2
  exact ⟨z,j,v,t,f,b⟩

end
end R5ZHZYL.Front
