import R5WLetterMinGlyph

/-! 每个内部长度都能选出一个有最小前缀的实际项。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WLetterMin
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WKeys Classical
open HeadClock R5WDescent R5WPrices R5WChanges
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  (names : BareRun.Named H)
variable {p : Point V → Prop} (d : Nat)

/-- 所有更小的项都与此项共享前 k 个符号。 -/
def Initial (H : HeadData V) (p : Point V → Prop) (d : Nat) (k : Num V) (z : Point V) :=
  p z ∧ ∀ w, p w → Diff (stream R H d w) (stream R H d z) →
    ∀ j < k, stream R H d w j = stream R H d z j

variable {r s : X → Old V} {a b : X → Num V}
include names in
theorem pair (x : Term H Γ (old ∘ r)) (i : Term H Γ (nat ∘ a))
    (y : Term H Γ (old ∘ s)) (j : Term H Γ (nat ∘ b)) :
    PairTest H (up Γ nat) (fun z => stream R H d (r z.1,a z.1) z.2)
      (fun z => stream R H d (s z.1,b z.1) z.2) := by
  have u := rise_test R names x (Eval.number H (a := a) i)
  have v := rise_test R names y (Eval.number H (a := b) j)
  have t : Calc H (up Γ nat) (Prod.snd : X × Num V → Num V) := Eval.number H (Term.snd H _ _)
  exact text_test R names (x := r ∘ Prod.fst) (y := s ∘ Prod.fst) (x.fst _) (y.fst _)
    (u.fst nat) (v.fst nat) (sum_test R names (Eval.constant H (span H d)) t)

include names in
theorem initial_def (sm : Low H p) {k : X → Num V} (t : Calc H Γ k)
    (x : Term H Γ (old ∘ r)) (i : Term H Γ (nat ∘ a)) :
    Def H Γ (fun z => Initial R H p d (k z) (r z,a z)) := by
  refine (sm x i).and ?_
  simp only [Prod.forall]
  refine Safe.allOld H ?_
  intro Y Δ π m y e
  have h := pair R names d (r := y ∘ Prod.fst) (a := Prod.snd)
    (s := r ∘ π ∘ Prod.fst) (b := a ∘ π ∘ Prod.fst)
    (e.fst _) (Term.snd H _ _) ((m.term x).fst _) ((m.term i).fst _)
  have l : Calc H (up (up Δ nat) nat) (Prod.snd : (Y × Num V) × Num V → Num V) :=
    Eval.number H (Term.snd H _ _)
  have lt := lt_test R names l (((m.num t).fst nat).fst nat)
  have cmp := PairTest.first R names (s := fun z : Y × Num V => stream R H d (y z.1,z.2))
    (t := fun z => stream R H d (r (π z.1),a (π z.1))) h
  exact ((sm (r := y ∘ Prod.fst) (i := Prod.snd) (e.fst nat) (Term.snd H _ _)).imp
    (cmp.imp ((lt.imp h.eq).all (numbers H)))).all (numbers H)

include names in
theorem initial (sm : Low H p) (ne : ∃ z, p z) (k : Num V) :
    ∃ z, Initial R H p d k z := by
  have t : Def H {nat} (fun n => ∃ z, Initial R H p d n z) := by
    refine existsPoint ?_
    intro Y Δ π m r x i a
    have h : Term H {nat} (nat (V := V)) := .inl rfl
    exact initial_def R names d sm (Eval.number H (a := π) (m.term h)) x a
  apply names.frame.induction _ (t.forget.reals H) _ k
  intro n ih
  rcases R.cases_num n with rfl|⟨v,rfl⟩
  · obtain ⟨z,h⟩ := ne
    exact ⟨z,h,fun _ _ _ i l => ((R5WBlocks.zero_le R i).not_gt l).elim⟩
  have l : v < R.S v := (R5WBlocks.lt_next R).mpr le_rfl
  rw [← congrFun (congrFun R.less v) _] at l
  have small : Low H (Initial R H p d v) := by
    intro Y Δ r i x a
    exact initial_def R names d sm (Eval.constant H v) x a
  obtain ⟨z,h,m⟩ := leastAt R names (p := Initial R H p d v) small (ih v l) d v
  refine ⟨z,h.1,fun w g u i a => ?_⟩
  rcases ((R5WBlocks.lt_next R).mp a).eq_or_lt with rfl|r
  · have wv : Initial R H p d i w := ⟨g,fun y f b j c =>
      (h.2 y f (diff_trans b u) j c).trans (h.2 w g u j c).symm⟩
    refine le_antisymm ?_ (m w wv)
    obtain ⟨j,t',b⟩ := u
    rcases lt_trichotomy i j with e|rfl|e
    · exact (t' _ e).le
    · exact b.le
    exact (b.ne (h.2 w g ⟨j,t',b⟩ j e)).elim
  exact h.2 w g u i r
end
end R5WLetterMin
