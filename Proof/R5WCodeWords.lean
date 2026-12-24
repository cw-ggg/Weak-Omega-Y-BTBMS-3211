import R5WCodeStrict

/-! Guard the audited words themselves so the projected relation is
strictly linear in every head, including across nonstandard gaps. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5WCode
open TBMSY.BTBMS.NER WeakE R4Reverse OmegaY.PTO OneY.PairPTO.ACA OmegaY.PTO.Gap Thin Reduct TBMS.Native Denumerable
open R5KProgram.Finite
variable {n k : Nat}

theorem lex_swap {α : Type} (f : α → α → Ordering) (xs ys : List α)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, f y x = (f x y).swap) :
    lexRun (ys.map f) xs = (lexRun (xs.map f) ys).swap := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons,lexRun,h x (by simp) y (by simp),
        ih ys (fun a ha b hb => h a (by simp [ha]) b (by simp [hb]))]
      cases f x y <;> rfl

theorem cmp_swap (x y : Expr) : TBMS.Native.cmp y x = (TBMS.Native.cmp x y).swap := by
  rw [TBMS.Native.cmp,TBMS.Native.cmp,expr_comparators,expr_comparators]
  apply lex_swap
  intro a ha b _
  rw [columnCmp,columnCmp,column_comparators,column_comparators]
  apply lex_swap
  intro u hu v _
  unfold entryCmp
  rcases Nat.lt_trichotomy u.1 v.1 with e|e|e
  · rw [Nat.compare_eq_lt.mpr e,Nat.compare_eq_gt.mpr e]; rfl
  · rw [e,Nat.compare_eq_ite_lt,if_neg (lt_irrefl _),if_neg (lt_irrefl _)]; exact cmp_swap u.2 v.2
  · rw [Nat.compare_eq_gt.mpr e,Nat.compare_eq_lt.mpr e]; rfl
termination_by ec x
decreasing_by exact (lt_entry _ _ hu).trans (lt_column _ _ ha)

theorem word_linear (D : Nat → Prop) :
    IsStrictTotalOrder {x // D x} (fun a b => precedes a.val b.val) where
  irrefl := fun a => irrefl (r := ExprLt) (ofNat Expr a.val)
  trans := fun a b c h g => @IsTrans.trans Expr ExprLt _ _ _ _ h g
  trichotomous := by
    intro a b h g
    apply Subtype.ext
    have e : ofNat Expr a.val = ofNat Expr b.val := by
      apply (cmp_eq_iff _ _).mp
      unfold precedes ExprLt at h g
      rw [cmp_swap] at g
      cases d : TBMS.Native.cmp (ofNat Expr a.val) (ofNat Expr b.val)
      · exact (h d).elim
      · rfl
      · exact (g (by rw [d]; rfl)).elim
    simpa only [encode_ofNat] using congrArg Encodable.encode e

namespace Decoder
variable (D : Decoder n)

def tests : Source (allowed n) precedes := ⟨D.audit,D.compare⟩

def refineAudit (c : Checked D.tests) : Decoder n := { D with audit := c.test }

def Linear : Prop := ∀ {U : Type} {V : Nat → U → U → Prop} (H : HeadData V),
    IsStrictTotalOrder _ (edgeAt (Eliminate.relation H) D.tests.dom D.tests.rel)

theorem refineLinear (c : Checked D.tests) : (D.refineAudit c).Linear := fun H => c.head H

theorem audited (n : Nat) : ∃ D : Decoder n, D.Linear := by
  obtain ⟨D⟩ := decoder n
  obtain ⟨g⟩ := protect D.tests (word_linear _)
  exact ⟨_,D.refineLinear g⟩

theorem raw {N : Type} {W : Nat → N → N → Prop} {B : N → Prop}
    (h : Descent.Path W (D.lower W) B) :
    Descent.Path W (Descent.restrict W D.tests.dom D.tests.rel) B := by
  intro i
  obtain ⟨x,a,b,j,y,t,u,d,e,l⟩ := h i
  exact ⟨x,a,b,j,y,t,u,d.1,e.1,l⟩

end Decoder

theorem iso_words (h : ∀ n, ∃ D : Decoder n, D.SafeWords (n+1)) :
    Nonempty (R5Local.belowF ≃r Before) :=
  R5Local.iso_of_certificates fun n => (h n).elim fun D p => D.certificate p

end R5WCode
