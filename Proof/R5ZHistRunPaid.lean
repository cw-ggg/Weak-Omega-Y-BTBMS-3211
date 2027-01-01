import R5ZHistRunQuiet
/-! 所有正在读取的内价共同标记已经进入的宿主。每一层只读实际被付款的槽。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {w d x y z i p q : ℕ} {a b c l : Column} {G H J K : Forest} {P R T A : Stack} {M : List ℕ}

inductive Paid : List ℕ → ℕ → Forest → Prop where
  | make {M : List ℕ} {z : ℕ} {R : Stack} : (∀ P c T, R = P ++ c::T →
      ∀ x ∈ M, Light x (z+P.length) c) →
      (∀ P c T, R = P ++ c::T → ∀ e ∈ c, Paid ((z+P.length)::M) (z+P.length+1) e.2) →
      Paid M z (forest R)

def Ticket (M : List ℕ) (z : ℕ) (c : Column) :=
    (∀ x ∈ M, Light x z c) ∧ ∀ e ∈ c, Paid (z::M) (z+1) e.2

theorem Paid.node (u : ∀ P c T, R = P ++ c::T → Ticket M (z+P.length) c) : Paid M z (forest R) :=
  .make (fun _ _ _ e => (u _ _ _ e).1) (fun _ _ _ e => (u _ _ _ e).2)

theorem paid_empty (M : List ℕ) (z : ℕ) : Paid M z Tree.empty := .node (by simp)

theorem Paid.line (f : Paid M z (forest R)) (e : R = P ++ c::T) : Ticket M (z+P.length) c := by
  cases f with
  | make u f => exact ⟨u _ _ _ e,f _ _ _ e⟩

theorem paid_cons : Paid M z (forest (c::R)) ↔ Ticket M z c ∧ Paid M (z+1) (forest R) := by
  constructor
  · intro u
    refine ⟨u.line (P := []) rfl,.node ?_⟩
    intro P a T e
    have f := u.line (P := c::P) (by rw [e];rfl)
    rw [show z+(c::P).length = z+1+P.length by simp;omega] at f
    exact f
  rintro ⟨v,t⟩
  apply Paid.node
  intro P a T e
  cases P with
  | nil => obtain ⟨rfl,_⟩ := List.cons.inj e;exact v
  | cons b P =>
    rw [show z+(b::P).length = z+1+P.length by simp;omega]
    exact t.line (List.cons.inj e).2

theorem paid_append : Paid M z (forest (P ++ R)) ↔ Paid M z (forest P) ∧ Paid M (z+P.length) (forest R) := by
  induction P generalizing z with
  | nil => exact ⟨fun h => ⟨paid_empty _ _,h⟩,And.right⟩
  | cons b P ih =>
    rw [List.cons_append,paid_cons,ih,paid_cons,and_assoc,show z+(b::P).length=z+1+P.length by simp;omega]

theorem paid_shift (l : w ≤ z) : Paid (M.map (shiftVal w d)) (z+d) (shift w d G) ↔ Paid M z G := by
  induction n : sizeOf G using Nat.strongRecOn generalizing z M G with
  | ind m ih =>
    cases G with
    | node R =>
      have step {P : Stack} {c : Column} {T : Stack} (e : R = P ++ c::T) :
          Ticket (M.map (shiftVal w d)) (z+P.length+d) (move w d c) ↔ Ticket M (z+P.length) c := by
        unfold Ticket
        rw [List.forall_mem_map]
        apply and_congr
        · simp only [light_shift (w := w) (show w ≤ z+P.length by omega)]
        rw [move,mapCol_eq_map,List.forall_mem_map]
        apply forall_congr';intro a;apply forall_congr';intro u
        have k := List.sizeOf_lt_of_mem (show c ∈ R by rw [e];simp)
        have h := List.sizeOf_lt_of_mem u
        have t : sizeOf a.2 < m := by
          cases a;rw [Tree.node.sizeOf_spec] at n;rw [Prod.mk.sizeOf_spec] at h;simp;omega
        have v := ih _ t (M := (z+P.length)::M) (z := z+P.length+1) (by omega) rfl
        rw [List.map_cons,show shiftVal w d (z+P.length) = z+P.length+d by rw [shiftVal,if_pos (by omega)],
          show z+P.length+1+d=z+P.length+d+1 by omega] at v
        exact v
      change Paid _ _ (shift _ _ (forest R)) ↔ _
      rw [Phys.shift_cols]
      constructor
      · intro h
        refine .node ?_
        intro P c T e
        have f := h.line (P := P.map (move w d)) (by rw [e,List.map_append,List.map_cons])
        rw [List.length_map,show z+d+P.length=z+P.length+d by omega] at f
        exact (step e).mp f
      intro h
      refine .node ?_
      intro P c T e
      obtain ⟨Q,b,U,k,rfl,rfl,rfl⟩ := split_map e
      rw [List.length_map,show z+d+Q.length=z+Q.length+d by omega]
      exact (step k).mpr (h.line k)

theorem pay_to_place (a : Paid M z G) (v : Place z G P c H) :
    ∃ L, M ⊆ L ∧ Ticket L (z+P.length) c := by
  induction a generalizing P c H with
  | @make M z R u t ih =>
    rcases v.cases' with ⟨T,e,_⟩|⟨B,b,T,q,F,U,e,h,f,rfl⟩
    · exact ⟨_,List.Subset.refl _,u _ _ _ e,t _ _ _ e⟩
    obtain ⟨L,j,k⟩ := ih B b T e _ h f
    exact ⟨L,fun _ m => j (List.mem_cons_of_mem _ m),by
      rw [show z+(B ++ [b] ++ U).length = z+B.length+1+U.length by simp;omega];exact k⟩

end R5Z.HistRun
