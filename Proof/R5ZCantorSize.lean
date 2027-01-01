import R5ZCantorNative
/-! A computed bound accompanies each constructed form. -/
set_option autoImplicit false
namespace R5Z.Cantor
open Ordinal hiding zero
open scoped Ordinal
open Form
variable {α : Type}

structure Sized (α : Type) where
  term : Form α
  budget : ℕ
  bound : depth term ≤ budget

namespace Sized

def nil : Sized α := ⟨zero,1,le_rfl⟩
def single (a : α) : Sized α := ⟨atom a,1,le_rfl⟩

theorem depth_put (a b : Form α) : depth (put a b) ≤ max (depth a) (depth b) + 1 := by
  cases a <;> cases b <;> first | exact le_rfl | exact (le_max_left _ _).trans (Nat.le_succ _)

def join (a b : Sized α) : Sized α :=
  ⟨put a.term b.term,max a.budget b.budget + 1,
    (depth_put _ _).trans (Nat.add_le_add_right (max_le_max a.bound b.bound) _)⟩

def collect (v : List (Sized α)) : Sized α := v.foldr join nil

theorem form (v : List (Sized α)) : (collect v).term = number (v.map term) := by
  induction v with
  | nil => rfl
  | cons a v ih => exact congrArg (put a.term) ih

end Sized

variable {r : α → Ordinal.{0}}

theorem normal_number (es : List (Form α)) (h : ∀ a ∈ es, Normal r a)
    (p : es.Pairwise (fun a b => val r b ≤ val r a)) :
    Normal r (number es) ∧ val r (number es) = (es.map (fun a => ω ^ val r a)).sum := by
  induction es with
  | nil => exact ⟨.empty,rfl⟩
  | cons e t ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp p
    have he := h _ List.mem_cons_self
    obtain ⟨ht,z⟩ := ih (fun y m => h y (List.mem_cons_of_mem _ m)) b
    refine ⟨he.fold ht (by change ∀ u ∈ parts (number t), val r u ≤ val r e;rw [parts_number];exact a),?_⟩
    change val r (put e (number t)) = _
    rw [he.put_val,z,List.map_cons,List.sum_cons]

end R5Z.Cantor
