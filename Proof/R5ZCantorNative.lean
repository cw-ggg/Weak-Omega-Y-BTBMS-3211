import R5ZCantorMap
import R5ZCompare
/-! Native names for the fixed-point leaves of the two expansions. -/
set_option autoImplicit false
namespace R5Z.Cantor
open Ordinal hiding zero
open scoped Ordinal
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (Before rho)
open R5WReselectReview (Cut below)
open R5TriProbe (R)
open R5Translator (Translation EqualRank)
open BTBMS (Forest)

structure Names (α : Type) where
  point : Type
  raw : point → α
  rank : point → Ordinal.{0}
  inject : Function.Injective raw
  unique : Function.Injective rank
  initial : ∀ t k, k ≤ rank t → ∃ x, rank x = k

noncomputable def Y : Names (List ℕ) where
  point := GeneratedExpr
  raw x := x.val.val
  rank := rho
  inject _ _ e := Subtype.ext (Subtype.ext e)
  unique _ _ e := (typein_inj Before).mp e
  initial t _ h := typein_surj Before (h.trans_lt (typein_lt_type Before t))

noncomputable def B : Names Forest where
  point := Cut
  raw x := x.val.val
  rank := R
  inject _ _ e := Subtype.ext (Subtype.ext e)
  unique := by
    letI := R5WEqualityWindow.orderF
    intro x y e
    rw [R5TriProbe.position,R5TriProbe.position] at e
    exact (typein_inj below).mp e
  initial := by
    letI := R5WEqualityWindow.orderF
    intro t k h
    rw [R5TriProbe.position] at h
    obtain ⟨z,eq⟩ := typein_surj below (h.trans_lt (typein_lt_type below t))
    exact ⟨z,(R5TriProbe.position z).trans eq⟩

variable {α β : Type}
namespace Names
variable (N : Names α)

noncomputable def score (x : α) : Ordinal.{0} := by
  classical
  exact if h : ∃ p, N.raw p = x then N.rank h.choose else 0

@[simp] theorem read (p : N.point) : N.score (N.raw p) = N.rank p := by
  have h : ∃ x, N.raw x = N.raw p := ⟨_,rfl⟩
  rw [score,dif_pos h,N.inject h.choose_spec]

theorem fixed {x : α} (h : ω ^ N.score x = N.score x) :
    ∃ p, N.raw p = x ∧ ω ^ N.rank p = N.rank p := by
  by_cases q : ∃ p, N.raw p = x
  · obtain ⟨p,rfl⟩ := q
    rw [N.read] at h
    exact ⟨_,rfl,h⟩
  rw [score,dif_neg q] at h
  exact ((opow_pos 0 omega0_pos).ne' h).elim

theorem identify (x y : α) (h : ω ^ N.score x = N.score x) (e : N.score x = N.score y) : x = y := by
  obtain ⟨p,rfl,_⟩ := N.fixed h
  obtain ⟨q,rfl,_⟩ := N.fixed (x:=y) (by rw [← e];exact h)
  rw [read,read] at e
  exact congrArg N.raw (N.unique e)

theorem exists_unique (x : N.point) : ∃! t, Normal N.score t ∧ val N.score t = N.rank x := by
  obtain ⟨t,h,w⟩ := represent (r:=N.score) (N.rank x) (by
    intro k l _
    obtain ⟨y,rfl⟩ := N.initial x k l
    exact ⟨_,N.read y⟩)
  exact ⟨t,⟨h,w⟩,fun _ a => Normal.unique N.identify a.1 h (a.2.trans w.symm)⟩

end Names

theorem y_score (p : GeneratedExpr) : Y.score p.val.val = rho p := Y.read p
theorem b_score (p : Cut) : B.score p.val.val = R p := B.read p

theorem scores {x : List ℕ} {b : Forest} (h : EqualRank x b) : Y.score x = B.score b := by
  obtain ⟨p,q,rfl,rfl,e⟩ := h
  rw [y_score,b_score,e]

theorem transfer (f : Translation) (n : ℕ) {a : Form (List ℕ)} {b : Form Forest} :
    run f.toOrdinary n a = some b ↔ run f.toWeak n b = some a :=
  ⟨inverse f.inverse, inverse (fun x y => (f.inverse y x).symm)⟩

theorem pair (f : Translation) {n : ℕ} {a : Form (List ℕ)} {b : Form Forest}
    (h : run f.toOrdinary n a = some b) :
    (Normal Y.score a ↔ Normal B.score b) ∧ val Y.score a = val B.score b := by
  have eq : ∀ x y, f.toOrdinary x = some y → Y.score x = B.score y :=
    fun _ _ k => scores (f.sound k)
  exact ⟨⟨normal eq h,normal (fun x y l => (eq y x ((f.inverse _ _).mpr l)).symm)
    ((transfer f n).mp h)⟩,(evaluation eq h).1⟩

end R5Z.Cantor
