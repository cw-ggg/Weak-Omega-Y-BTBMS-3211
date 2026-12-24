import R5WKeysBase
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WKeys
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool R5WFreeze R5WChanges Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder A] [LinearOrder B]
variable {I J : Type} [LinearOrder I] {a b c : I → A}

theorem diff_trans (l : Diff a b) (r : Diff b c) : Diff a c := by
  obtain ⟨i,p,s⟩ := l
  obtain ⟨j,q,t⟩ := r
  rcases lt_trichotomy i j with h|rfl|h
  · exact ⟨i,fun k e => (p _ e).trans (q _ (e.trans h)),s.trans_eq (q _ h)⟩
  · exact ⟨i,fun k e => (p _ e).trans (q _ e),s.trans t⟩
  exact ⟨j,fun k e => (p _ (e.trans h)).trans (q _ e),(p _ h).trans_lt t⟩

theorem diff_irrefl (u : I → A) : ¬ Diff u u := by
  rintro ⟨_,_,l⟩; exact l.false

omit [Zero (Num V)] in
theorem num_order (names : BareRun.Named H) (i j : Num V) (q : Tests V lessIndex = fun x y => x < y) :
    (letI := numOrder H; i < j) ↔ i < j := (num_lt names i j).symm.trans (by rw [q])

/- The first disagreement exists by numerical regularity, even on nonstandard indices. -/
include R in
theorem realize (names : BareRun.Named H) (row : J → Num V → A)
    (test : ∀ x y, Def H {nat} (fun i => row x i < row y i)) :
    ∃ (K : Type) (_ : LinearOrder K) (key : J → K),
      (∀ x y, key x < key y ↔ Diff (row x) (row y)) ∧ (∀ x y, key x = key y ↔ row x = row y) := by
  have tri (x y) : ¬ Diff (row x) (row y) → ¬ Diff (row y) (row x) → row x = row y := by
    intro h k
    by_contra ne
    have t : Def H {nat} (fun i => row x i ≠ row y i) :=
      ((test x y).or (test y x)).congr fun _ => ne_iff_lt_or_gt.symm
    obtain ⟨i,d,m⟩ := leastNum H t.forget (Function.ne_iff.mp ne)
    have p : ∀ j < i, row x j = row y j := fun j l => not_not.mp (m _ ((num_order names j i R.less).mpr l))
    exact d.lt_or_gt.elim (fun l => h ⟨i,p,l⟩) (fun l => k ⟨i,fun j e => (p j e).symm,l⟩)
  obtain ⟨K,o,key,e⟩ := R5WBlocks.cuts (fun x y => Diff (row x) (row y)) (by
    intro x y z
    refine ⟨diff_irrefl _,fun l r => diff_trans l r,fun p q r => ?_⟩
    have a := tri x y p (fun h => q (diff_trans h r))
    change Diff (row x) (row z) at r; rw [a] at r;exact q r)
  refine ⟨K,o,key,e,fun x y => ⟨fun h => tri x y ?_ ?_,fun h => ?_⟩⟩
  · rw [← e,h]; exact lt_irrefl _
  · rw [← e,h]; exact lt_irrefl _
  apply le_antisymm <;> apply le_of_not_gt <;> rw [e,h] <;> exact diff_irrefl _

structure PairTest (H : HeadData V) (Γ : Set (X → U)) (a b : X → A) : Prop where
  lt : Def H Γ (fun x => a x < b x)
  gt : Def H Γ (fun x => b x < a x)

namespace PairTest
variable {f g : X → A} {u v : X → B}

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem eq (p : PairTest H Γ f g) : Def H Γ (fun x => f x = g x) :=
  (p.lt.or p.gt).neg.congr (fun _ => (not_congr ne_iff_lt_or_gt.symm).trans not_not)

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem lex (p : PairTest H Γ f g) (q : PairTest H Γ u v) :
    PairTest H Γ (fun x => toLex (f x,u x)) (fun x => toLex (g x,v x)) := by
  exact ⟨(p.lt.or (p.eq.and q.lt)).congr fun _ => by rw [Prod.Lex.lt_iff];rfl,
    (p.gt.or (p.eq.and q.gt)).congr fun _ => by rw [Prod.Lex.lt_iff];simp only [ofLex_toLex,eq_comm]⟩

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem pad {P Q : X → Prop} (p : PairTest H Γ f g) (l : Def H Γ P) (r : Def H Γ Q) :
    PairTest H Γ (fun x => if P x then (↑(f x) : WithBot A) else ⊥)
      (fun x => if Q x then (↑(g x) : WithBot A) else ⊥) := by
  constructor
  · refine (r.and (l.imp p.lt)).congr fun x => ?_
    by_cases h : P x <;> by_cases k : Q x <;> simp [h,k]
  refine (l.and (r.imp p.gt)).congr fun x => ?_
  by_cases h : P x <;> by_cases k : Q x <;> simp [h,k]
variable {s t : X → Num V → A}
include R in
theorem first (names : BareRun.Named H)
    (p : PairTest H (up Γ nat) (fun z => s z.1 z.2) (fun z => t z.1 z.2)) :
    Def H Γ (fun x => Diff (s x) (t x)) := by
  have ord : Def H (up (up Γ nat) nat) (fun z => z.2 < z.1.2) :=
    (Def.mem (Term.snd H _ _) ((Term.snd H _ _).fst _)).congr fun _ => num_order names _ _ R.less
  have eq : Def H (up (up Γ (nat (V := V))) nat) (fun z => s z.1.1 z.2 = t z.1.1 z.2) := by
    apply p.eq.comp (fun z : (X × Num V) × Num V => (z.1.1,z.2))
    rintro _ (rfl|⟨⟨a,h⟩,rfl⟩)
    · exact Term.snd H _ _
    exact ((show Term H Γ a from .inl h).fst _).fst _
  exact (((ord.imp eq).all (numbers H)).and p.lt).ex (numbers H)

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem all_eq (H : HeadData V) (p : PairTest H (up Γ nat) (fun z => s z.1 z.2) (fun z => t z.1 z.2)) :
    Def H Γ (fun x => s x = t x) := (p.eq.all (numbers H)).congr fun _ => by exact ⟨funext,congrFun⟩
end PairTest
end
end R5WKeys
