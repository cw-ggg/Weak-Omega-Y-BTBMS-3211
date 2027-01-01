import R5ZCrownThinFront

/-! 余段由序数左消去和相对薄词唯一性确定。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.CrownThin
open OmegaY.Normalization Scale R5Series Ordinal
open OmegaY.Expansion Dynamics
open Thin (Shape Block expo)
open Letter (Relative)
open scoped Ordinal
variable {s t p u v r : Expr} {a : List ℕ}

theorem Parts.force (f : Parts s p u) (z : Shape v) (m : Relative v)
    (e : expo s = cost p + expo v) : u = v :=
  f.shape.unique f.valid z m (add_left_cancel (f.sum.symm.trans e))

theorem Parts.limit (f : Parts s p u) : cost p ≤ expo s := by
  rw [f.sum];exact le_self_add

theorem principal (h : Block s) : IsPrincipal (· + ·) (expo s) := by
  obtain ⟨_,_,_,_,v,z,w,_⟩ := Thin.split_three h
  rw [Thin.block_expo v z w];exact isPrincipal_add_omega0_opow _

theorem after_three (h : Letter.Thin s) (k : Relative s) (z : Block t) (m : Relative t)
    (w : t.val = s.val ++ 3 :: a) :
    (normal t).val = front (normal s).val ++ t.val.tail := by
  obtain ⟨p,u,f⟩ := parts (.inr h)
  obtain ⟨q,v,g⟩ := parts (.inr z.toThin)
  obtain rfl := stable h k z.toThin m (by decide : 3 < 4) w f g
  have l : s.val < t.val := Letter.prefix_strict ⟨_,w.symm⟩ (by rw [w];simp)
  have y : expo s < expo t := lt_of_not_ge (fun b => l.not_ge ((Thin.expo_order z.toThin m h k).mp b))
  have e := (principal z).add_eq_right (f.limit.trans_lt y)
  have d := g.force (.inr z.toThin) m e.symm
  rw [g.word,d,f.initial]

theorem Parts.rest (f : Parts s p u) (h : Block s) (k : Relative s) :
    u.val = [1] ∨ u = s := by
  rcases f.shape with v|v
  · exact .inl v
  have b : 0 < expo u := wt_pos (by rw [code_n];exact Thin.thin_length v)
  have l : cost p < expo s := by rw [f.sum];exact lt_add_of_pos_right _ b
  exact .inr (f.force (.inr h.toThin) k ((principal h).add_eq_right l).symm)

/-- 只给第一块加冠。包含第一块的标准代表中没有 2 的情形。 -/
theorem after_two (h : Block s) (z : Shape r) (w : t.val = Thin.join s r 0) (m : Relative t) :
    (normal t).val = (normal s).val ++ r.val.tail := by
  obtain ⟨k,l,_⟩ := (Thin.cons_relative h z w).mp m
  have b := Thin.join_start h.toThin z w
  have e := Thin.join_add h.toThin z w
  have y : t.val = s.val ++ r.val.tail := by simpa [Thin.join] using w
  rcases Thin.shape_cases z with a|⟨c,a⟩
  · rw [a,List.append_nil] at y ⊢
    rw [show t = s from Subtype.ext y]
  obtain ⟨p,u,f⟩ := parts (.inr h.toThin)
  obtain ⟨q,v,g⟩ := parts (.inr b)
  obtain rfl := stable h.toThin k b m (by decide : 2 < 4) (by rw [y,a] : t.val = s.val ++ 2::c) f g
  rw [g.word,f.word]
  rcases f.rest h k with d|rfl
  · rw [f.sum,Shape.one d,add_zero] at e
    rw [g.force z l e,d,List.tail_cons,List.append_nil]
  have i := f.sum
  have j : expo t = cost p + expo t := by rw [e,← add_assoc,← i]
  rw [g.force (.inr b) m j,y,List.append_assoc]
  obtain ⟨_,v⟩ := h.start
  rw [v];rfl

end R5Z.CrownThin
