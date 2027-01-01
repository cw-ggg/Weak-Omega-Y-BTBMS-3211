import R5ZCrownThinBlock

/-! arithmetic.cpp 的 `find_ix(t, 2, 2)`、`take`、`primitive` 和 `sub`。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.CrownThin
open OmegaY.Normalization Scale R5Series
open OmegaY.Expansion Dynamics
open Thin (Shape Block)
open Letter (Loop Relative)
open Cantor.Weak (Word)
variable {s t u r : Expr} {w y : Word}

def cut (w : Word) := 2 + (w.drop 2).idxOf 2

def Primitive (w y : Word) := ∃ s r : Expr, s.val = w ∧ Loop s r ∧ y = r.val

def Run (w y : Word) := if w.length ≤ 1 then y = w else
  ∃ z, Primitive (w.take (cut w)) z ∧ y = z ++ w.drop (cut w)

theorem primitive_iff (h : Block s) (k : Relative s) :
    Primitive s.val y ↔ y = (normal s).val := by
  constructor
  · rintro ⟨v,r,d,g,e⟩
    obtain rfl : v = s := Subtype.ext d
    rw [e,(block_iff h k).mp g]
  intro e;exact ⟨_,_,rfl,block_loop h k,e⟩

theorem cut_eq (b : Block s) (z : Shape u) (e : t.val = Thin.join s u 0) :
    cut t.val = len s ∧ t.val.take (cut t.val) = s.val ∧ t.val.drop (cut t.val) = u.val.tail := by
  have a : t.val = s.val ++ u.val.tail := by simpa [Thin.join] using e
  have l := Thin.thin_length b.toThin
  have c : cut t.val = len s := by
    rw [cut,a,List.drop_append_of_le_length l,List.idxOf_append_of_notMem b.single,List.length_drop]
    have q : u.val.tail.idxOf 2 = 0 := by
      rcases Thin.shape_cases z with y|⟨_,y⟩
      · rw [y];rfl
      rw [y,List.idxOf_cons_self]
    rw [q];unfold len at *;omega
  rw [c,a,len,List.take_left,List.drop_left];simp

theorem singleton (e : t.val = [1]) : normal t = t := by
  have h : t = Dynamics.take (OmegaY.PTO.root 0).val 1 := Subtype.ext e
  exact (OmegaY.Normalization.fixed t).mpr (h.symm ▸ (OmegaY.PTO.root 0).property.take 1)

theorem run_iff (h : Shape t) (k : Relative t) : Run t.val y ↔ y = (normal t).val := by
  rcases h with e|b
  · rw [singleton e,Run,if_pos (by rw [e];exact le_rfl)]
  obtain ⟨s,u,g,z,w,_⟩ := Thin.split_two b
  have f := ((Thin.cons_relative g z w).mp k).1
  obtain ⟨_,l,r⟩ := cut_eq g z w
  rw [Run,if_neg (Thin.thin_length b).not_ge,l,r,after_two g z w k]
  simp only [primitive_iff g f,exists_eq_left]

theorem run_unique (h : Shape t) (k : Relative t) : ∃! y, Run t.val y := by
  simp only [run_iff h k];exact ⟨_,rfl,fun _ e => e⟩

theorem run_normal (h : Shape t) (k : Relative t) :
    Run t.val r.val ↔ Generated r ∧ rank r = rank t := by
  rw [run_iff h k,← normal_iff]
  exact ⟨fun e => Subtype.ext e.symm,fun e => congrArg Subtype.val e.symm⟩

end R5Z.CrownThin
