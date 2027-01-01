import R5ZPhysDepth

/-! 实补链的唯一性、闭合上界及保护固定。 -/
set_option autoImplicit false
namespace R5Z.Phys.Protect
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT R5Z.Guard
variable {g : Port} {A B : Stack} {c : Column} {F G H J K : Forest}

theorem horizontal_same (a : Horizontal A B c H) (b : Horizontal A B c K) : H = K := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem bit_same {P R : Stack} {l t : Column} {p r : ℕ}
    (e : lastBit P l p H = lastBit R t r K) : P = R ∧ l = t ∧ p = r ∧ H = K := by
  simpa only [lastBit,forest,Tree.node.injEq,List.append_singleton_inj,Prod.mk.injEq] using e

theorem close_same (a : Closes A F H) (b : Closes A F K) : H = K := by
  generalize y : F = X at b
  induction a generalizing X K with
  | empty =>
    cases b with
    | empty => rfl
    | flat => simp [Tree.empty,forest] at y
    | deep => simp [Tree.empty,forest] at y
  | flat off u =>
    cases b with
    | empty => simp [Tree.empty,forest] at y
    | flat _ v =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := bit_same y
      exact horizontal_same u v
    | deep on _ _ =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := bit_same y
      exact (on off).elim
  | deep on _ u ih =>
    cases b with
    | empty => simp [Tree.empty,forest] at y
    | flat off _ =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := bit_same y
      exact (on off).elim
    | deep _ t v =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := bit_same y
      obtain rfl := ih _ rfl t
      exact horizontal_same u v

def Protected (g : Port) (A : Stack) (F H : Forest) := Closes A (beta g F) H

theorem Protected.lower (a : Protected g A F H) (sealed : Sealed A F) : H ≤ F :=
  (Closes.le_iff a sealed).mpr (beta_le g F)

theorem Protected.stable (a : Protected g A F H) (sealed : Sealed A F) : beta g H = beta g F := by
  have le := beta_mono g (Closes.ext a)
  rw [beta_fixed] at le
  exact le_antisymm (beta_mono g (a.lower sealed)) le

theorem Protected.fixed (a : Protected g A F H) (sealed : Sealed A F) :
    ∀ K, Protected g A H K ↔ K = H := by
  intro K
  unfold Protected
  rw [a.stable sealed]
  exact ⟨fun b => close_same b a,fun e => e.symm ▸ a⟩

theorem Protected.mono (a : Protected g A F H) (b : Protected g A G K)
    (sealed : Sealed A K) (le : F ≤ G) : H ≤ K :=
  (Closes.le_iff a sealed).mpr ((beta_mono g le).trans (Closes.ext b))

theorem Protected.restore (a : Protected g A F F) (b : Protected g A G K)
    (top : Sealed A G) (sealed : Sealed A K) : F ≤ K ↔ F ≤ G :=
  ⟨fun t => t.trans (b.lower top),a.mono b sealed⟩

/-- 检验截短以前的末降件仍在即够。重补后体不必原样躲过首截。 -/
theorem held (d : Closes A G H) (sealed : Sealed A H)
    (b : Protected g A H K) (after : Sealed A K) (kept : G ≤ beta g H) : K = H :=
  le_antisymm (b.lower sealed) ((d.le_iff after).mpr (kept.trans (Closes.ext b)))

end R5Z.Phys.Protect
