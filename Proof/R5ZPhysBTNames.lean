import R5ZPhysBTRequired

/-! (8) 第三类按实际外号检验。 -/
set_option autoImplicit false
namespace R5Z.PhysBT
open BTBMS Scan Closure R5Z.BT

private theorem atom_fixed (x : ℕ) (a : GAtom (Bool × ℕ))
    (e : GAtom.map (kappaLabel x 1 1) a = a) :
    GAtom.map ((fun p : ℕ => if p < x then (false,p) else (true,p-x)) ∘
      fun k : Bool × ℕ => if k.1 then x+k.2 else k.2) a = a := by
  obtain ⟨i,j,k⟩ := a
  induction k using WithBot.recBotCoe with
  | bot => rfl
  | coe k =>
    have fix : kappaLabel x 1 1 k = k := by
      have eq : (↑(kappaLabel x 1 1 k) : WithBot (Bool × ℕ)) = ↑k :=
        congrArg (fun a => (ofLex (ofLex a).2).2) e
      exact WithBot.coe_injective eq
    suffices h : (if (if k.1 then x+k.2 else k.2) < x then (false,if k.1 then x+k.2 else k.2)
        else (true,(if k.1 then x+k.2 else k.2)-x)) = k from
      congrArg (fun q : Bool × ℕ => ((i,j,(↑q : WithBot (Bool × ℕ))) : GAtom (Bool × ℕ))) h
    obtain ⟨b,p⟩ := k
    cases b with
    | false =>
      have h : p < x := by
        by_contra! l
        simp [kappaLabel,l] at fix
      simp [h]
    | true => simp

theorem early_represented (x : ℕ) (k : Key) : early x k = true ↔ ∃ H, k = relKey x H := by
  rw [early,decide_eq_true_eq]
  constructor
  · intro e
    refine ⟨mount x k,?_⟩
    apply gword_injective
    rw [relKey,mount,treeMap_map,gword_map]
    have h := congrArg gword e
    rw [kappa,gword_map] at h
    symm
    apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
    intro a m
    exact atom_fixed x a (List.map_inj_left.mp (h.trans (List.map_id _).symm) a m)
  · rintro ⟨H,rfl⟩
    exact kappa_fix x 1 1 x le_rfl H

theorem late_iff (x : ℕ) (Q : List Key) : ¬Early x Q ↔ ∃ k ∈ Q, early x k = false := by
  unfold Early
  push Not
  exact exists_congr fun k => and_congr_right fun _ => by
    rw [Bool.eq_false_iff,ne_eq,early_represented,not_exists]

end R5Z.PhysBT
