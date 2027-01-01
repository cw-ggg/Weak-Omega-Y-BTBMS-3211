import R5ZSelfReverseGrid
/-! 有限个小序交错仍小于同一 ω 幂。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5ZSelfReverse.Mixed
open Ordinal
noncomputable section
variable {m : ℕ}

def cost {d : ℕ} : (Fin d → O) → O :=
  Nat.rec (motive:=fun k => (Fin k → O) → O) (fun _ => 0)
    (fun _ prev f => mix (f 0) (prev (fun i => f i.succ))) d

theorem add_axis (f : Fin (m+1) → O) : cost f = mix (f 0) (cost (fun i => f i.succ)) := rfl

theorem small {a : O} {f : Fin m → O} (h : ∀ i, f i < ω ^ a) : cost f < ω ^ a := by
  induction m with
  | zero => exact opow_pos _ omega0_pos
  | succ m ih => exact closed _ (h 0) (ih (fun i => h i.succ))

theorem mono {f g : Fin m → O} (h : ∀ i, f i ≤ g i) : cost f ≤ cost g := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact le (h 0) (ih (fun i => h i.succ))

theorem strict {f g : Fin m → O} (h : ∀ i, f i ≤ g i) (l : ∃ i, f i < g i) : cost f < cost g := by
  induction m with
  | zero => obtain ⟨i,_⟩ := l;exact Fin.elim0 i
  | succ m ih =>
    rw [add_axis,add_axis]
    rcases Fin.exists_fin_succ.mp l with a|a
    · exact (first a _).trans_le (le le_rfl (mono fun i => h i.succ))
    exact (second (ih (fun i => h i.succ) a) _).trans_le (le (h 0) le_rfl)

variable {A : Type} {r : A → A → Prop} [IsWellOrder A r]

theorem budget (f : A → O) (h : ∀ x y, r x y → f x < f y) :
    ∀ x, typein r x ≤ f x := by
  intro x
  induction x using (IsWellFounded.wf (r:=r)).induction with
  | h x ih =>
    apply le_of_forall_lt
    intro o t
    obtain ⟨y,rfl⟩ := typein_surj r (t.trans (typein_lt_type r x))
    have l := (typein_lt_typein r).mp t
    exact (ih y l).trans_lt (h y x l)

def past (r : A → A → Prop) [IsWellOrder A r] (P : Fin m → A → Prop) (x : A) (i : Fin m) :=
  ⨆ y : {t : Subtype (P i) // r t.val x}, Order.succ (typein (Subrel r (P i)) y.val)

theorem shuffle {a : O} (P : Fin m → A → Prop) (h : ∀ x, ∃ i, P i x)
    (p : ∀ i, type (Subrel r (P i)) < ω ^ a) : type r < ω ^ a := by
  let c i := type (Subrel r (P i))
  let f (x : A) := cost (past r P x)
  have q (x y : A) (l : r x y) : f x < f y := by
    apply strict
    · intro i
      apply Ordinal.iSup_le
      exact fun t => Ordinal.le_iSup (fun v : {u : Subtype (P i) // r u.val y} =>
        Order.succ (typein (Subrel r (P i)) v.val)) ⟨t.val,_root_.trans t.property l⟩
    obtain ⟨i,e⟩ := h x
    refine ⟨i,?_⟩
    let t : Subtype (P i) := ⟨x,e⟩
    have k : past r P x i ≤ typein (Subrel r (P i)) t :=
      Ordinal.iSup_le fun u => Order.succ_le_of_lt ((typein_lt_typein _).mpr u.property)
    exact k.trans_lt (Order.succ_le_iff.mp (Ordinal.le_iSup (fun v : {u : Subtype (P i) // r u.val y} =>
        Order.succ (typein (Subrel r (P i)) v.val)) ⟨t,l⟩))
  apply lt_of_le_of_lt _ (small (f:=c) p)
  apply le_of_forall_lt
  intro o t
  obtain ⟨x,rfl⟩ := typein_surj r t
  obtain ⟨i,e⟩ := h x
  have b := budget f q x
  have eq : past r P x i ≤ typein (Subrel r (P i)) ⟨x,e⟩ :=
    Ordinal.iSup_le fun u => Order.succ_le_of_lt ((typein_lt_typein _).mpr u.property)
  exact b.trans_lt (strict (fun j => Ordinal.iSup_le fun _ =>
    Order.succ_le_of_lt (typein_lt_type _ _)) ⟨i,eq.trans_lt (typein_lt_type _ _)⟩)
end
end R5ZSelfReverse.Mixed
