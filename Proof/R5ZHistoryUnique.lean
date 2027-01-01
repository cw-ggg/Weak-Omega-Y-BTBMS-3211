import R5ZHistoryPeel
/-! 逆保护用到的去链操作有唯一结果。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {A P R T U : Stack} {p : ℕ} {l : Column} {F B D : Forest}

theorem strips_nontrivial {c : Column} (h : Strips A [] (P ++ [c])) : False := by
  have t := h.prefix.length_le
  simp at t

theorem peel_empty (e : Peels A Tree.empty D) : D = Tree.empty := by
  cases e with
  | empty => rfl
  | flat k _ | deep k _ _ => exact (strips_nontrivial k).elim

theorem split_peel (e : Peels A (forest R) D) (h : Strips A R (P ++ [l ++ [(p,F)]])) :
    (Skip (A.length+P.length) F ∧ D = lastBit P l p F) ∨
    (¬Skip (A.length+P.length) F ∧ ∃ G, Peels (A ++ P ++ [l ++ [(p,F)]]) F G ∧
      D = lastBit P l p G) := by
  cases e with
  | empty => exact (strips_nontrivial h).elim
  | flat k m =>
    obtain ⟨rfl,v⟩ := List.append_singleton_inj.mp (h.unique k)
    obtain ⟨rfl,z⟩ := List.append_singleton_inj.mp v
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
    exact .inl ⟨m,rfl⟩
  | deep k m n =>
    obtain ⟨rfl,v⟩ := List.append_singleton_inj.mp (h.unique k)
    obtain ⟨rfl,z⟩ := List.append_singleton_inj.mp v
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
    exact .inr ⟨m,_,n,rfl⟩

theorem Peels.unique (h : Peels A F B) (k : Peels A F D) : B = D := by
  induction h generalizing D with
  | empty => exact (peel_empty k).symm
  | flat a b => exact ((split_peel k a).resolve_right (fun z => z.1 b)).2.symm
  | deep a b _ ih =>
    obtain ⟨_,_,v,rfl⟩ := (split_peel k a).resolve_left (fun z => b z.1)
    rw [ih v]

theorem peel_restore (a : Formed F) (h : Sealed A F) : ∃! B, Peels A F B ∧ Closes A B F := by
  obtain ⟨B,t⟩ := peels_exist a A
  exact ⟨_,⟨t,t.close h⟩,fun _ y => y.1.unique t⟩

end R5Z.History
