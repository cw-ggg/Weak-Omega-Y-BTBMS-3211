import R5WLetterRowsSource
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5WLetterRows
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WFreeze R5WGoodPart R5WArrivals R5WJoin
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : R5WCode.Decoder n} {Q : R5WHistory.Extra n}
  {U Y : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) (i : Fin (n+1))
local notation "H₀" => M.toHeadData
variable {Γ : Set (Y → U)} {r a s : Y → Old V} {k j v : Y → Num V}

theorem finger_def (a : Term H₀ Γ (old ∘ r)) (b : Calc H₀ Γ k) (t : Calc H₀ Γ j) :
    Calc H₀ Γ (fun z => finger X i (r z) (k z) (j z)) := by
  have x := R5WKeys.apply_test R X.audit.names Raw.PR.id.succ b
  exact R5WPrices.index_def R D X.audit.names a x (R5WKeys.sum_test R X.audit.names
    (R5WPrices.offset_def R D X.audit.names X.audit.test (n-i.val) a x) t)

theorem position_def (h : Term H₀ Γ (old ∘ r)) (b : Calc H₀ Γ k) (t : Calc H₀ Γ j)
    (u : Term H₀ Γ (nat ∘ v)) (w : Term H₀ Γ (old ∘ s)) :
    Def H₀ Γ (fun z => Frame R (mother H₀ R (r z)) (finger X i (r z) (k z) (j z)) (v z) ∧
      ticket H₀ (r z) (dataAt X i (r z) (k z) (j z) (v z)) = s z) := by
  have p := R5WKeys.pair_test R X.names (R5WKeys.addr_test R X.names h) (finger_def X i h b t)
  refine Def.and (p.bind (numbers H₀) (S := fun z => Frame R (R.left z.2) (R.right z.2) (v z.1)) ?_ |>.congr ?_) ?_
  · have e := Safe.test_def R X.names frame_pr (z := Prod.snd) (y := v ∘ Prod.fst)
      (Term.snd H₀ _ _) (u.fst _)
    simp only [R.left_pair,R.right_pair] at e; exact e
  · intro z; simp only [mother,R.left_pair,R.right_pair]
  have q := R5WKeys.pair_test R X.names p (R5WKeys.pair_test R X.names (Eval.number H₀ (a := v) u)
    (Eval.constant H₀ (num H₀ (n-i.val))))
  refine q.useNum (S := fun z => ticket H₀ (r z.1) z.2 = s z.1) ?_
  exact (Safe.pair_old_def (H := H₀) (x := r ∘ Prod.fst) (y := OldInduction.old H₀ ∘ Prod.snd)
    (z := s ∘ Prod.fst) (w.fst _) (h.fst _) (Term.snd H₀ _ _)).congr fun _ => NameCode.pair_eq.symm

theorem candidate_test (active : ActiveTest X.rows) :
    Test H₀ (up {old} old) (fun z => Candidate X i z.1 z.2) := by
  let F := fun a s r k j v => X.rows.active r k ∧
    R5WPrices.Letter X.letters (R5WPrices.partAt X.audit (n-i.val) r k j) a ∧
    Frame R (mother H₀ R r) (finger X i r k j) v ∧ ticket H₀ r (dataAt X i r k j v) = s
  suffices f : Test H₀ (up {old} old) (fun z => ∃ r k j v, F z.1 z.2 r k j v) by
    refine f.congr ?_
    intro z
    constructor
    · rintro ⟨r,k,j,v,u,h⟩;exact ⟨⟨(r,k),u⟩,j,v,h⟩
    rintro ⟨x,j,v,h⟩;exact ⟨_,_,j,v,x.property,h⟩
  have a : Var {old} (old (V := V)) := rfl
  refine ((ctx X.names (objects H₀)).extend (objects H₀)).exObj ?_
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
  refine (lift₂ (x := r ∘ ρ ∘ σ ∘ τ) (y := k ∘ σ ∘ τ) active x y).and ?_
  exact .ofDef ((R5WPrices.part_def X.audit X.letters (n-i.val) (x := r ∘ ρ ∘ σ ∘ τ)
    (y := Prod.fst ∘ π ∘ ρ ∘ σ ∘ τ) (x.term H₀) co jj ((q.var (a.fst _)).term H₀)).and
      (position_def X i (r := r ∘ ρ ∘ σ ∘ τ) (s := Prod.snd ∘ π ∘ ρ ∘ σ ∘ τ) (v := v)
        (x.term H₀) co jj (d.term H₀) ((q.var (Var.snd _ _)).term H₀)))

def Canonical (a s : Old V) := Opt X.pre.p (Candidate X i a) s

theorem inputs : R5WArrivals.Inputs M X.pre X.pre.first :=
  bare_inputs R X.names X.ad X.k X.p X.h X.F X.adm X.priority (R5WKeys.localKey X.names X.read) _

theorem canonical_test (active : ActiveTest X.rows) :
    Test H₀ (up {old} old) (fun z => Canonical X i z.1 z.2) := by
  have a : Var {old} (old (V := V)) := rfl
  have f := candidate_test X i active
  refine f.and (((ctx X.names (objects H₀)).extend (objects H₀)).allObj ?_)
  intro T Θ _ π m y t
  exact (lift₂ (x := Prod.fst ∘ π) (y := y) f (m.var (a.fst _)) t).imp
    (lift₂ (x := Prod.snd ∘ π) (y := y) (inputs X).rank (m.var (Var.snd _ _)) t)

theorem canonical_unique (active : ActiveTest X.rows) {c : X.C} (h : Used X.audit i c) :
    ∃! s, Canonical X i (X.letters.code c) s := by
  refine opt_unique X.pre.p ?_ (exists_candidate X i h)
  apply (candidate_test X i active).read.comp (fun z => (X.letters.code c,z))
  rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
  · exact .inl rfl
  obtain rfl : j = old := hj
  exact BoundedDef.Term.const (X.letters.code c).val

def Reads (G : Grid R H₀) (a g : Old V) :=
  ∃ s, Canonical X i a s ∧ R5WBodies.Written (Write R G) s g

theorem reads_test (active : ActiveTest X.rows) (G : Grid R H₀) :
    Test H₀ (up {old} old) (fun z => Reads X i G z.1 z.2) := by
  have a : Var {old} (old (V := V)) := rfl
  refine ((ctx X.names (objects H₀)).extend (objects H₀)).exObj ?_
  intro T Θ _ π m s t
  exact (lift₂ (x := Prod.fst ∘ π) (y := s) (canonical_test X i active) (m.var (a.fst _)) t).and
    (lift₂ (x := s) (y := Prod.snd ∘ π) (Test.ofDef (write_def R X.names G)) t (m.var (Var.snd _ _)))

theorem unique {a g g' : Old V} {G : Grid R H₀}
    (h : Reads X i G a g) (l : Reads X i G a g') : g = g' := by
  obtain ⟨s,p,f⟩ := h
  obtain ⟨t,q,b⟩ := l
  obtain rfl := X.pre.p.injective (le_antisymm (p.2 t q.1) (q.2 s p.1))
  exact R5WBodies.written_unique H₀ f b

end
end R5WLetterRows
