import R5ZSelfReverseBlocks
/-! 两个可独立下降的序数的秩，在本文件中直接按两轴归纳。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZSelfReverse.Mixed
open Ordinal
noncomputable section
abbrev O := Ordinal.{0}
abbrev prior := Prod.Lex (α:=O) (β:=O) (· < ·) (· < ·)

theorem wf : WellFounded prior := lt_wf.prod_lex lt_wf

def atPos {x : O} (i : x.ToType) : O := typein (α:=x.ToType) (· < ·) i

theorem allPos {u x : O} (h : u < x) : ∃ i : x.ToType, atPos i = u := by
  unfold atPos
  apply typein_surj (α:=x.ToType) (· < ·)
  simpa using h

def norm (p : O × O) : O := wf.fix (C:=fun _ => O) (fun (q : O × O) f =>
  max (⨆ i : q.1.ToType, Order.succ (f (atPos i,q.2) (.left _ _ (typein_lt_self i))))
      (⨆ j : q.2.ToType, Order.succ (f (q.1,atPos j) (.right _ (typein_lt_self j))))) p

def mix (x y : O) := norm (x,y)
variable {x y u v z : O}

theorem formula (x y : O) : mix x y =
    max (⨆ i : x.ToType, Order.succ (mix (atPos i) y))
        (⨆ j : y.ToType, Order.succ (mix x (atPos j))) := by
  unfold mix norm;rw [WellFounded.fix_eq]

theorem major (l : ∀ a < x, mix a y < z) (r : ∀ b < y, mix x b < z) : mix x y ≤ z := by
  rw [formula];exact max_le
    (Ordinal.iSup_le fun i => Order.succ_le_of_lt (l _ (typein_lt_self i)))
    (Ordinal.iSup_le fun i => Order.succ_le_of_lt (r _ (typein_lt_self i)))

theorem first (h : u < x) (y : O) : mix u y < mix x y := by
  obtain ⟨i,rfl⟩ := allPos h
  rw [formula x y];exact Order.succ_le_iff.mp ((Ordinal.le_iSup _ i).trans (le_max_left _ _))

theorem second (h : v < y) (x : O) : mix x v < mix x y := by
  obtain ⟨j,rfl⟩ := allPos h
  rw [formula x y];exact Order.succ_le_iff.mp ((Ordinal.le_iSup _ j).trans (le_max_right _ _))

theorem le (a : u ≤ x) (b : v ≤ y) : mix u v ≤ mix x y :=
  ((show StrictMono (fun t => mix t v) from fun _ _ h => first h _).monotone a).trans
    ((show StrictMono (mix x) from fun _ _ h => second h _).monotone b)

theorem diff {a b c : O} (h : a ≤ b) (l : b < c) : b-a < c-a := by
  rw [←add_lt_add_iff_left a,Ordinal.add_sub_cancel_of_le h,Ordinal.add_sub_cancel_of_le (h.trans l.le)]
  exact l

theorem shift (l : ∀ i < u, ∀ j ≤ y, mix i j < z) (r : ∀ i ≤ x, ∀ j < v, mix i j < z) :
    mix x y ≤ z + mix (x-u) (y-v) := by
  induction x using Ordinal.lt_wf.induction generalizing y with
  | h x hx =>
    induction y using Ordinal.lt_wf.induction with
    | h y hy =>
      apply major
      · intro i h
        rcases lt_or_ge i u with p|p
        · exact (l i p y le_rfl).trans_le (self_le_add_right _ _)
        exact (hx i h l (fun a b => r a (b.trans h.le))).trans_lt
          (add_lt_add_right (first (diff p h) _) _)
      intro j h
      rcases lt_or_ge j v with p|p
      · exact (r x le_rfl j p).trans_le (self_le_add_right _ _)
      exact (hy j h (fun a b c d => l a b c (d.trans h.le))).trans_lt
        (add_lt_add_right (second (diff p h) _) _)
end
end R5ZSelfReverse.Mixed
