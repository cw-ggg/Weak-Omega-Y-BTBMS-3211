import R5ZCantorComplete
/-! Raw inputs. A successful ordinary readback certifies membership in the strict cut. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Z.Cantor.Exchange
open R5Translator (Translation EqualRank)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open Roots (raw)
open Weak (Word decompose assemble)
open BTBMS (Forest)
open Form
open Ordinal hiding zero
open scoped Ordinal
variable (f : Translation)

def toOrdinary (w : Word) := if Weak.valid w then BT.toB f (decompose w) else none

def candidate (z : Forest) : Option Word := (BT.toY f z).map assemble

def toWeak (z : Forest) : Option Word := do
  let y ← candidate f z
  if toOrdinary f y = some z then some y else none

theorem weak_ok (x : GeneratedExpr) : toOrdinary f (raw x) = BT.toB f (decompose (raw x)) :=
  if_pos ((Weak.valid_iff _).mpr ⟨x,rfl⟩)

theorem forward {w : Word} {z : Forest} (h : toOrdinary f w = some z) : EqualRank w z := by
  unfold toOrdinary at h
  split at h
  · next l =>
      obtain ⟨x,rfl⟩ := (Weak.valid_iff _).mp l
      obtain ⟨y,p,e⟩ := BT.soundB f (Weak.decompose_rank x).1 h
      exact ⟨x,y,rfl,p,((Weak.decompose_rank x).2.symm.trans e.symm)⟩
  contradiction

theorem native (x : GeneratedExpr) (y : Cut) :
    toOrdinary f (raw x) = some y.val.val ↔ candidate f y.val.val = some (raw x) := by
  rw [weak_ok,BT.both f (Weak.decompose_rank x).1 y,candidate,Option.map_eq_some_iff]
  apply exists_congr;intro t
  refine and_congr_right fun w => ?_
  have v := (BT.soundY f w).1
  rw [Weak.assemble,Weak.expand_iff Weak.strong_ok Weak.crown_ok _ v x]
  exact ⟨fun e => by rw [e,(Weak.decompose_rank x).2],fun e =>
    Normal.unique Y.identify v (Weak.decompose_rank x).1 (e.trans (Weak.decompose_rank x).2.symm)⟩

theorem checked (w : Word) (z : Forest) :
    toWeak f z = some w ↔ candidate f z = some w ∧ toOrdinary f w = some z := by
  cases e : candidate f z with
  | none => simp [toWeak,e]
  | some y => by_cases q : toOrdinary f y = some z <;> simp [toWeak,e,q] <;> grind

theorem inverse (w : Word) (z : Forest) : toOrdinary f w = some z ↔ toWeak f z = some w := by
  rw [checked]
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  obtain ⟨x,y,rfl,rfl,_⟩ := forward f h
  exact (native f x y).mp h

def translation : Translation where
  toOrdinary := toOrdinary f
  toWeak := toWeak f
  inverse := inverse f
  sound := forward f

theorem ordinary_ok (y : Cut) : toWeak f y.val.val = candidate f y.val.val := by
  cases w : candidate f y.val.val with
  | none => simp [toWeak,w]
  | some s =>
    obtain ⟨t,h,rfl⟩ := Option.map_eq_some_iff.mp w
    obtain ⟨x,q,_⟩ := Weak.assemble_rank t (BT.soundY f h).1
    exact (inverse f _ _).mp (by rw [q];exact (native f x y).mpr (q ▸ w))

theorem order {s t : Word} {z v : Forest} (p : toOrdinary f s = some z) (q : toOrdinary f t = some v) :
    s < t ↔ z < v := by
  obtain ⟨x,y,rfl,rfl,h⟩ := forward f p
  obtain ⟨a,b,rfl,rfl,k⟩ := forward f q
  rw [← R5Global.less x a,← R5TriProbe.compare y b,h,k]

theorem exactY (x : GeneratedExpr) : (∃ z, toOrdinary f (raw x) = some z) ↔
    ∀ w ∈ leaves (decompose (raw x)).term, ∃ z, f.toOrdinary w = some z := by
  rw [weak_ok,← accepts]
  simp only [BT.toB, Option.map_eq_some_iff]
  exact ⟨fun ⟨_,_,h,_⟩ => ⟨_,h⟩,fun ⟨_,h⟩ => ⟨_,_,h,rfl⟩⟩

theorem exactB (x : Cut) : (∃ w, toWeak f x.val.val = some w) ↔
    ∀ z ∈ leaves (BT.cnf x.val.val).term, ∃ w, f.toWeak z = some w := by
  rw [ordinary_ok,← BT.exactly]
  simp only [candidate,Option.map_eq_some_iff]
  exact ⟨fun ⟨_,_,h,_⟩ => ⟨_,h⟩,fun ⟨_,h⟩ => ⟨_,_,h,rfl⟩⟩

theorem atom_iff (x : GeneratedExpr) : (∃ w, (decompose (raw x)).term = atom w) ↔ ω ^ rho x = rho x := by
  rw [← (Weak.decompose_rank x).1.fixed,(Weak.decompose_rank x).2]

theorem calls (x : GeneratedExpr) (non : ω ^ rho x ≠ rho x) {w : Word}
    (h : w ∈ leaves (decompose (raw x)).term) :
    ∃ y : GeneratedExpr, raw y = w ∧ ω ^ rho y = rho y ∧ rho y < rho x ∧ w < raw x := by
  have p := (Weak.decompose_rank x).1
  obtain ⟨y,rfl,u⟩ := Y.fixed (supported p w h).1
  have ne : ∀ b, (decompose (raw x)).term ≠ atom b := fun b e => non ((atom_iff x).mp ⟨b,e⟩)
  have small := normal_smaller p ne _ h
  rw [Y.read,(Weak.decompose_rank x).2] at small
  exact ⟨y,rfl,u,small,(R5Global.less _ _).mp small⟩

theorem totalY : (∀ x : GeneratedExpr, ∃ z, toOrdinary f (raw x) = some z) ↔
    ∀ x : GeneratedExpr, ω ^ rho x = rho x → ∃ z, f.toOrdinary (raw x) = some z := by
  constructor
  · intro h x u
    obtain ⟨w,e⟩ := (atom_iff x).mpr u
    have v : Y.score w = rho x := by rw [← (Weak.decompose_rank x).2,e,val_atom]
    have eq : w = raw x := Y.identify _ _ (by rw [v,u]) (v.trans (y_score x).symm)
    exact (exactY f x).mp (h x) _ (by rw [e,eq];exact List.mem_singleton_self _)
  · intro h x
    apply (exactY f x).mpr
    intro w p
    obtain ⟨y,rfl,u⟩ := Y.fixed (supported (Weak.decompose_rank x).1 w p).1
    exact h y u

theorem totalB : (∀ x : Cut, ∃ w, toWeak f x.val.val = some w) ↔
    ∀ x : Cut, ω ^ R x = R x → ∃ s, f.toWeak x.val.val = some s := by
  simp_rw [exactB,← BT.exactly]
  exact BT.total f

def reference : Translation := translation Compare.reference

def combined : Translation := Compare.reference.merge reference

theorem keeps {s : Word} {z : Forest} (h : Compare.reference.toOrdinary s = some z) :
    combined.toOrdinary s = some z := (Translation.merge_iff _ _ _ _).mpr (.inl h)

end R5Z.Cantor.Exchange
