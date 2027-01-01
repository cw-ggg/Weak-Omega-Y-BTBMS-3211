import R5LowCut

/-! 两次在第一列后插入根的副本。末列若是同胞，则父号为 k；无同胞时顶行是第三行。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZEvenLow
open BM BM.Table TBMSY.Band
variable {h k i r n : ℕ}

def edge (k i r : ℕ) :=
  if i ≤ k then (if r + k ≤ i + 3 then i-1 else 0) else if r ≤ 2 then k else 0

def grid (h k n : ℕ) := Table.build h (n+k) (edge k)

@[simp] theorem size (h k n : ℕ) : (grid h k n).n = n+k := rfl

theorem cell (u : 3 ≤ h) (a : 0 < i) (b : i ≤ n+k) (v : 0 < r) :
    (grid h k n).p i r = edge k i r := by
  rcases le_or_gt r h with l|l
  · exact Table.build_p b v l (by unfold edge; split_ifs <;> omega)
  rw [above _ l];unfold edge;split_ifs <;> omega

theorem first (P : Table h) {j : ℕ} (a : j ≤ 1) (r : ℕ) : P.p j r = 0 := by
  by_cases e : j = 0
  · rw [e,Table.zero]
  have := P.lt (by omega : 0 < j) r
  omega

theorem ordinary (u : 3 ≤ h) (l : 2 ≤ k) (v : k ≤ 4) (n : ℕ) : (grid h k n).Ordinary := by
  apply Ordinary.of_ne
  intro i r e
  obtain ⟨b,_,a⟩ := (grid h k n).bound (Nat.succ_pos r) e
  rw [size] at b
  have pos : 0 < i := by omega
  have ii : 1 < i := lt_of_not_ge (fun hi => e (first _ hi _))
  rw [cell u pos b (Nat.succ_pos _)] at e ⊢
  cases r with
  | succ r =>
    rw [cell u pos b (Nat.succ_pos _)]
    suffices edge k i (r+1) = edge k i (r+1+1) by rw [this];exact .refl _
    unfold edge at *;split_ifs at * <;> omega
  | zero =>
    rw [Table.base]
    by_cases t : i ≤ k
    · rw [edge,if_pos t,if_pos (by omega)];exact .refl _
    rw [edge,if_neg t,if_pos (by decide)]
    rcases (show k ≤ i-1 by omega).eq_or_lt with d|d
    · rw [d];exact .refl _
    apply Chain.step
    rw [cell u (by omega) (by omega) (by decide),edge,if_neg (by omega),if_pos (by decide)]
    exact .refl _

theorem witness (u : 3 ≤ h) (l : 2 ≤ k) (v : k ≤ 3) (n : ℕ) :
    Witness (grid h k n) 1 (4-k) 1 2 := by
  have t : Twig (grid h k n) 1 := by
    apply Twig.of_chain (by rw [size]; omega)
    intro i a b
    rw [size] at b
    rw [cell u (by omega) b (by decide),edge];split_ifs <;> omega
  refine ⟨by decide,by omega,le_rfl,by decide,by rw [size];omega,?_,t,?_,
    (ordinary u l (by omega) n).marked⟩
  · rw [cell u (by decide) (by omega) (by omega),edge,if_pos l,if_pos (by omega)]
  apply t.path.trans
  apply Chain.step
  rw [cell u (by decide) (by omega) (by decide),edge,if_pos l,if_pos (by omega)]
  exact .refl _

theorem no_except (u : 3 ≤ h) (l : 2 ≤ k) (v : k ≤ 3) (n : ℕ) :
    ¬(grid h k n).Except 1 (4-k) := by
  intro b
  have w := witness u l v n
  have e := w.live.root_eq.symm.trans b.1
  have a : 0 < (grid h k n).top := w.live
  have c := b.2
  rw [size,cell u (by omega) le_rfl a,edge] at e
  split at e
  · next z =>
    have y : 3 ≤ (grid h k n).top := le_of_not_gt fun t => by
      have f := (grid h k n).top_zero t
      rw [size,cell u (by omega) le_rfl (by omega),edge,if_pos z,if_pos (by omega)] at f
      omega
    omega
  rw [if_pos (by omega)] at e;omega

theorem twin (u : 3 ≤ h) (l : 2 ≤ k) (v : k ≤ 3) (n : ℕ) :
    Twin (grid h k n) (grid h (k+1) n) 1 (4-k) := by
  have f (i : ℕ) (a : 1 < i) (b : i ≤ n+k) (r : ℕ) (hr : 0 < r) :
      (grid h (k+1) n).p (i+1) r = move 1 1 ((grid h k n).p i r) := by
    rw [cell u (by omega) (by omega) hr,cell u (by omega) b hr]
    unfold edge move;split_ifs <;> omega
  refine ⟨by decide,by rw [size];omega,rfl,?_,?_,fun a b => f _ a b.le,?_⟩
  · intro j a r;rw [first _ a,first _ a]
  · intro r hr
    rw [first _ le_rfl,cell u (by decide) (by omega) hr,edge,if_pos (by omega)]
    split_ifs <;> omega
  intro r hr
  rw [if_neg (fun z => no_except u l v n z.2)]
  exact f (n+k) (by omega) le_rfl r hr

theorem mass_eq {D : Ordinal} [Scope D] (F : Axis D) (u : 3 ≤ F.ht)
    (a : ∀ r, F.Atom r) (n : ℕ) : mass F (grid F.ht 2 n) = mass F (grid F.ht 4 n) :=
  (twin_mass (witness u le_rfl (by decide : 2 ≤ 3) n) (twin u le_rfl (by decide) n) (a _) (a _)).trans
    (twin_mass (witness u (by decide : 2 ≤ 3) le_rfl n) (twin u (by decide) le_rfl n) (a _) (a _))
end R5ZEvenLow
