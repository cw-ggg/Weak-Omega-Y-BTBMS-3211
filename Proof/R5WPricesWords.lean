import R5WPricesBands
import R5WFreezeSelect

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WPrices
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WChanges R5WChart Classical
open HeadClock R5WLogic R5WRegister R5WDescent R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {n : Nat} (D : R5WCode.Decoder n) (names : BareRun.Named H)
  {x : X → Old V} {u i j : X → Num V}

abbrev col (H : HeadData V) (r : Old V) := R5WBranches.head R (address R H r)

def normal (H : HeadData V) (f : Old V → Num V → A) (r : Old V) (k : Num V) :=
  word R D (col R H r) (f r) k

include names in
theorem calc₂ {F : Raw.Func} (h : Raw.PR F) (a : Calc H Γ i) (b : Calc H Γ j) :
    Calc H Γ (fun z => F R (R.pair (i z) (j z))) := by
  have q : Calc H Γ (fun z => R.pair (i z) (j z)) := by
    refine (a.fst nat).bind (numbers H) (S := fun z => R.pair z.2 (j z.1.1) = z.1.2) ?_
    refine ((b.fst nat).fst nat).bind (numbers H) (S := fun z => R.pair z.1.2 z.2 = z.1.1.2) ?_
    exact Safe.pair_def R names (s := fun z : ((X × Num V) × Num V) × Num V => z.1.2)
      (t := Prod.snd) (j := fun z => z.1.1.2) ((Term.snd H _ _).fst _) (Term.snd H _ _)
      (((Term.snd H _ _).fst _).fst _)
  obtain ⟨g,e⟩ := run_graph R names h
  refine (q.fst nat).bind (numbers H) (S := fun z => F R z.2 = z.1.2) ?_
  exact (Def.entry (Term.const H (.old g.property)) (Term.snd H _ _) ((Term.snd H _ _).fst _)).congr
    fun _ => (e _ _).trans eq_comm

def size (H : HeadData V) (r : Old V) (k : Num V) := count R D (col R H r) k k

def index (H : HeadData V) (r : Old V) (k s : Num V) :=
  if h : s < count R D (col R H r) k k then (pos R D h).choose else k

theorem form (f : Old V → Num V → A) (r : Old V) (k s : Num V) :
    normal R D H f r k s = if s < size R D H r k then (↑(f r (index R D H r k s)) : WithBot A) else ⊥ := by
  unfold normal word size index
  split <;> simp_all

include names in
theorem inputs (a : Term H Γ (old ∘ x)) (b : Calc H Γ i) :
    Calc H Γ (fun z => R.pair (col R H (x z)) (i z)) :=
  calc₂ R names Raw.PR.id ((Safe.column_read R names (get_pr R5WPool.loc_pr.left.left
    R5WPool.loc_pr.right)).comp x (by rintro _ rfl; exact a)) b

include names in
theorem size_def (a : Term H Γ (old ∘ x)) (b : Calc H Γ i) :
    Calc H Γ (fun z => size R D H (x z) (i z)) :=
  calc₂ R names (maxima D).count_pr (inputs R names a b) b

include names in
theorem flag (a : Calc H Γ i) (b : Term H Γ (nat ∘ j)) :
    Def H Γ (fun z => (maxima D).sees R (i z) (j z)) := by
  refine a.bind (numbers H) (S := fun z => (maxima D).sees R z.2 (j z.1)) ?_
  exact Safe.test_def R names (maxima D).test (z := Prod.snd) (y := j ∘ Prod.fst)
    (Term.snd H _ _) (b.fst _)

include names in
theorem index_def (a : Term H Γ (old ∘ x)) (b : Calc H Γ i) (d : Calc H Γ j) :
    Calc H Γ (fun z => index R D H (x z) (i z) (j z)) := by
  have u := inputs R names a b
  have t : Calc H (up Γ nat) (Prod.snd : X × Num V → Num V) := Eval.number H (Term.snd H _ _)
  have f := flag R D names (j := Prod.snd) (u.fst nat) (Term.snd H _ _)
  have y := calc₂ R names (maxima D).count_pr (u.fst nat) t
  have lo := R5WKeys.lt_test R names t (b.fst nat)
  have h := (R5WKeys.lt_test R names d (size_def R D names a b)).fst (nat (V := V))
  refine ((h.and (lo.and (f.and (Eval.num_eq y (d.fst nat))))).or (h.neg.and b)).congr ?_
  rintro ⟨r,s⟩
  change _ ↔ index R D H (x r) (i r) (j r) = s
  unfold index
  split <;> rename_i l
  · have e := (pos R D l).choose_spec
    refine ⟨fun g => ?_,fun q => .inl ⟨l,?_⟩⟩
    · obtain ⟨_,_,p,t⟩ := g.resolve_right fun q => q.1 l
      exact (maxima D).unique R ((sees ..).mpr e.2.1) p (e.2.2.trans t.symm)
    subst s;exact ⟨e.1,(sees ..).mpr e.2.1,e.2.2⟩
  exact ⟨fun g => (g.resolve_left fun q => l q.1).2,fun e => .inr ⟨l,e⟩⟩

variable [LinearOrder A] [LinearOrder B] (P : R5WKeys.Parts H A B)
include names in
theorem tri (x y : Old V) (a b : Num V) :
    let u := normal R D H P.height x a
    let v := normal R D H P.height y b
    Diff u v ∨ u = v ∨ Diff v u := by
  intro u v
  by_cases e : u = v
  · exact .inr (.inl e)
  have t : Calc H {nat} (id : Num V → Num V) := Eval.number H (.inl rfl)
  have l : Term H {nat} (old ∘ fun _ : Num V => x) := Term.const H (.old x.property)
  have r : Term H {nat} (old ∘ fun _ : Num V => y) := Term.const H (.old y.property)
  have p := index_def R D names (x := fun _ => x) l (Eval.constant H a) t
  have q := index_def R D names (x := fun _ => y) r (Eval.constant H b) t
  have h : R5WKeys.PairTest H {nat} (fun z => P.height x (index R D H x a z))
      (fun z => P.height y (index R D H y b z)) :=
    ⟨P.height_lt (r := fun _ => x) (s := fun _ => y) l r p q,
      P.height_lt (r := fun _ => y) (s := fun _ => x) r l q p⟩
  have w := h.pad (R5WKeys.lt_test R names t (Eval.constant H (size R D H x a)))
    (R5WKeys.lt_test R names t (Eval.constant H (size R D H y b)))
  have d : Def H {nat} (fun z => u z ≠ v z) := w.eq.neg.congr fun z => by
    rw [show u z = _ from form ..,show v z = _ from form ..]
    by_cases hx : z < size R D H x a <;> by_cases hy : z < size R D H y b <;> simp [hx,hy]
  obtain ⟨i,ne,m⟩ := leastNum H d.forget (Function.ne_iff.mp e)
  have g : ∀ j < i, u j = v j := fun _ l => not_not.mp (m _ ((R5WKeys.num_order names _ _ R.less).mpr l))
  exact ne.lt_or_gt.elim (fun z => .inl ⟨i,g,z⟩) (fun z => .inr (.inr ⟨i,fun _ h => (g _ h).symm,z⟩))
end
end R5WPrices
