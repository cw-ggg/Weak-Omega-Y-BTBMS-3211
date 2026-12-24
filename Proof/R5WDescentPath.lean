import R5WDescentFusion

/-! Internal path, strict descent through nonstandard gaps, and admissible tails. -/
set_option autoImplicit false
namespace R5WDescent
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {i : ℕ} {ex : Bool} {A : Raw (Tests V)}

theorem test_def (names : BareRun.Named H) (r : ℕ) {a b : X → Num V}
    (p : Term Γ (nat ∘ a)) (q : Term Γ (nat ∘ b)) : Def V Γ (fun x => Tests V r (a x) (b x)) := by
  obtain ⟨G⟩ := TestGraphs.graphs H BareRun.formula names.dom names.ok
  exact (Def.entry (Term.const (G.graph r)) p q).congr fun _ => (G.spec _ _ _).symm

theorem strictThrough (names : BareRun.Named H)
    (h : letI := numOrder H; KeyDecode.Numbers A) {R : Num V → Num V → Prop}
    (small : ∀ i, Def V {nat} (fun j => R i j))
    (step : ∀ j, R j (A.S j)) (trans : ∀ i j k, R i j → R j k → R i k) :
    letI := numOrder H
    ∀ i j, i < j → R i j := by
  letI := numOrder H
  intro i
  have m : Def V {nat} (fun j => i < j) := Def.mem (Term.const i.val) (.inl rfl)
  apply names.frame.induction _ ((m.imp (small i)).reals H)
  intro j ih lt
  rcases h.pred j with rfl|⟨k,rfl⟩
  · exact (h.zero _ ((h.agree _ _).mpr lt)).elim
  rcases ((h.lt_succ _ _).mp lt).eq_or_lt with rfl|l
  · exact step _
  exact trans _ _ _ (ih k ((h.agree _ _).mpr (h.step k)) l) (step k)

/-- Read exactly the given real. Transitivity is used only on the declared domain. -/
theorem path_raw (names : BareRun.Named H) (domCode : Option ℕ) (r : ℕ) {B : Num V → Prop}
    (real : Reals V B)
    (desc : Descent.Path (Tests V) (Descent.restrict (Tests V) domCode r) B)
    (lin : IsStrictTotalOrder {x // Descent.inside (Tests V) domCode x}
      (fun x y => Tests V r x.val y.val)) :
    letI := numOrder H
    ∃ f : Num V → Num V, Calc H {nat} f ∧
      (∀ n y, Descent.At (Tests V) B n y ↔ f n = y) ∧
      (∀ n, Descent.inside (Tests V) domCode (f n)) ∧
      ∀ n m, n < m → Tests V r (f m) (f n) := by
  letI := numOrder H
  obtain ⟨A,h,_⟩ := names.arithmetic
  choose f atF uniq edge using desc
  have read (n y) : Descent.At (Tests V) B n y ↔ f n = y :=
    ⟨uniq _ _,fun eq => eq ▸ atF n⟩
  have dom (n) := (edge n).choose_spec.choose_spec.2.2.2.1
  have step (n) : Tests V r (f (A.S n)) (f n) := by
    obtain ⟨j,y,t,u,v⟩ := edge n
    obtain rfl := (A.succ_graph _ _).mp t
    rw [(read _ _).mp u]
    exact v.2.2
  have compute : Calc H {nat} f := by
    obtain ⟨b,_,e⟩ := real
    let Γ := up {nat (V := V)} (nat (V := V))
    have first : Term {nat} (nat (V := V)) := .inl rfl
    have l : Def V (up Γ nat) (fun z => Tests V Raw.fstIndex z.2 z.1.1) :=
      test_def names _ (a := Prod.snd) (b := fun z : (Num V × Num V) × Num V => z.1.1)
        (Term.snd _ _) ((first.fst _).fst _)
    have r : Def V (up Γ nat) (fun z => Tests V Raw.sndIndex z.2 z.1.2) :=
      test_def names _ (a := Prod.snd) (b := fun z : (Num V × Num V) × Num V => z.1.2)
        (Term.snd _ _) ((Term.snd _ _).fst _)
    have bit : Def V (up Γ nat) (fun z => B z.2) := by
      rw [← e]; exact Def.mem (Term.snd _ _) (Term.const b)
    exact ((bit.and (l.and r)).ex (numbers H)).congr fun z => read z.1 z.2
  refine ⟨f,compute,read,dom,strictThrough names h (R := fun n m => Tests V r (f m) (f n))
    ?_ step ?_⟩
  · intro n
    exact Eval.useNum (H := H) compute (S := fun z => Tests V r z.2 (f n))
      (test_def names _ (a := Prod.snd) (b := fun _ => f n) (Term.snd _ _) (Term.const (f n).val))
  · intro n m k l r
    exact lin.trans ⟨f k,dom k⟩ ⟨f m,dom m⟩ ⟨f n,dom n⟩ r l

theorem path (names : BareRun.Named H) (T : Declared.Order) {B : Num V → Prop}
    (real : Reals V B)
    (desc : Descent.Path (Tests V) (Descent.restrict (Tests V) T.dom T.rel) B)
    (lin : IsStrictTotalOrder {x // Descent.inside (Tests V) T.dom x}
      (fun x y => Tests V T.rel x.val y.val)) :
    letI := numOrder H
    ∃ f : Num V → Num V, Calc H {nat} f ∧
      (∀ n y, Descent.At (Tests V) B n y ↔ f n = y) ∧
      (∀ n, Descent.inside (Tests V) T.dom (f n)) ∧
      ∀ n m, n < m → Tests V T.rel (f m) (f n) :=
  path_raw names T.dom T.rel real desc lin

/-- Decode any bounded old record from the numerical path. -/
theorem mapOld (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
    (closed : R4ReverseRecursion.NoNewReals V) {f : Num V → Num V}
    (compute : Calc M.toHeadData {nat} f) {r : Num V → Old V} (w : Eval V {nat} old r) :
    Admissible M.toHeadData (r ∘ f) := by
  have u : Eval V {nat} old (r ∘ f) := by
    refine Eval.useNum (H := M.toHeadData) (compute.fst old) (S := fun z => r z.2 = z.1.2) ?_
    apply Def.comp w (fun z : (Num V × Old V) × Num V => (z.2,z.1.2))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact (Term.snd _ _).fst _
    obtain rfl : j = nat := hj
    exact Term.snd _ _
  exact R4ReverseRecursion.sequence M names closed (fun n y => (r ∘ f) n = y) u
    (fun n => ⟨_,rfl,fun _ e => e.symm⟩)

theorem leastNum (H : HeadData V) {P : Num V → Prop} (p : Def V {nat} P) (e : ∃ n, P n) :
    letI := numOrder H
    ∃ n, P n ∧ ∀ j, j < n → ¬ P j := by
  letI := numOrder H
  obtain ⟨b,r,eq⟩ := p.reals H
  have spec (n : Num V) : Mem V n.val b ↔ P n := Iff.of_eq (congrFun eq n)
  obtain ⟨n,hn⟩ := e
  obtain ⟨x,m,min⟩ := regular H b ⟨_,(spec n).mpr hn⟩
  exact ⟨⟨x,r x m⟩,(spec _).mp m,fun j l q => min _ l ((spec j).mpr q)⟩

theorem priority (p : Ranking H) {A : Raw (Tests V)}
    (h : letI := numOrder H; KeyDecode.Numbers A) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ D : Tails (Num V) (Old V), (∀ d, D.admissible d → Admissible H d) → Priority D p.rank := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D read
  refine ⟨p.injective,?_⟩
  intro x y ax ay n diff
  obtain ⟨_,hx⟩ := read x ax
  obtain ⟨_,hy⟩ := read y ay
  have t : Term {nat} (nat (V := V)) := .inl rfl
  have eq : Def V {nat} (fun j => x j = y j) :=
    (hy.eval (n := id) t).bind (olds H) (hx.eval (n := id) t)
  obtain ⟨j,ne,mn⟩ := leastNum H eq.neg ⟨n,diff⟩
  exact ⟨j,le_of_not_gt fun l => mn _ l diff,ne,fun k l => not_not.mp (mn k l)⟩

/-- Addition in the named arithmetic supplies genuine shifts at every internal index. -/
theorem tails (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
    (closed : R4ReverseRecursion.NoNewReals V) {A : Raw (Tests V)}
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A) (mix : NatPlus.Mixed M.toHeadData A) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∃ D : Tails (Num V) (Old V), D.admissible = Admissible M.toHeadData ∧
      D.shift = (PA.numbers A).plus := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) h
  let B := PA.numbers A
  have add : PairGraph.Defines H B.plus := ⟨NatPlus.add,NatPlus.add_matrix,NatPlus.add_slots,
    fun w x y u σ => NatPlus.add_real H names.frame A h.zero h.succ mix (σ := σ) w x y u⟩
  have plus (n) : Calc H {nat} (B.plus n) :=
    Eval.op add (Eval.constant H n) (Eval.number H (a := id) (.inl rfl))
  have mono (n) : StrictMono (B.plus n) := by
    refine strictThrough names h (R := fun a b => B.plus n a < B.plus n b) ?_ ?_
      (fun _ _ _ => lt_trans)
    · exact fun a => Eval.num_lt (H := H) (Eval.constant H (B.plus n a)) (plus n)
    intro j
    rw [B.add_step]
    exact h.step _
  refine ⟨⟨Admissible H,B.plus,B.add_zero,mono,?_⟩,rfl,rfl⟩
  rintro d ⟨_,r⟩ n
  exact mapOld M names closed (plus n) (r.eval (n := id) (.inl rfl))

#print axioms test_def
#print axioms strictThrough
#print axioms path_raw
#print axioms path
#print axioms mapOld
#print axioms leastNum
#print axioms priority
#print axioms tails
end R5WDescent
