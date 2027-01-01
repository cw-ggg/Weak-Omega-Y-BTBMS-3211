import R5ZHistoryIndex
/-! 新添最低列中的内价按供应关系退回本层最后一列。不把其后体误作最低后体。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {w p q z i d : ℕ} {A B P R T U : Stack} {H V F J K G : Forest} {a b c l : Column}

def InnerCases (w : ℕ) (A : Stack) (V : Forest) (P : Stack) (a : Column) :=
  ∀ p F B c H, (p,F) ∈ a → Place (A.length+P.length+1) F B c H →
    Origin w A V (P ++ [a] ++ B) c H

theorem back_copy (k : InnerCases w A V P a)
    (s : closeLevel (A.length+P.length) a = U ++ b::R) : InnerCases w A V (P ++ [a] ++ U) b := by
  intro p F B c H m y
  have made : (closeLevel (A ++ P).length a)[U.length]? = some b := by
    rw [List.length_append,s,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  rw [show A.length + (P ++ [a] ++ U).length + 1 =
    (A ++ P).length+(U.length+1)+1 by simp;omega] at y
  obtain ⟨t,j,v⟩ := y
  rcases supply made m v with rfl|⟨n,q,G,W,r,J,slot,h,rfl,rfl,rfl⟩
  · exact .empty _ _ _ _ _
  rw [List.length_append] at h
  have old := k q G W r J (List.mem_of_getElem? slot) ⟨t,j,h⟩
  have f := Origin.copied made ⟨q,G,List.mem_of_getElem? slot,by rw [List.length_append];exact ⟨t,j,h⟩⟩ old
  have eq : added (A ++ P) a (U.length+1) = U ++ [b] := by
    rw [added,List.take_add_one,made,List.length_append,s,List.take_left];rfl
  rw [eq,← List.append_assoc] at f
  exact f

theorem inner_prefix (le : w < A.length) (b : Column) (T : Stack) (e : P = B ++ a::U) :
    InnerCases w A (forest (P.map (move w 1) ++ b::T)) B a := by
  intro p F L c H k y
  rw [e,List.map_append,List.map_cons,List.append_assoc,List.cons_append]
  have mem : (shiftVal w 1 p,shift w 1 F) ∈ move w 1 a := by
    rw [move,mapCol_eq_map];exact List.mem_map.mpr ⟨_,k,rfl⟩
  apply Origin.enter _ mem (.inl rfl) k y
  rw [show A.length+B.length+1 = (A ++ B ++ [a]).length by simp [Nat.add_assoc]] at y
  exact Origin.whole w (by simp;omega) y

theorem shift_present (w : ℕ) (m : F ≠ Tree.empty) : shift w 1 F ≠ Tree.empty := by
  exact ((shift_lt_shift w 1).mpr (Forest.empty_lt m)).ne'

theorem place_present (m : Place z F B c H) : F ≠ Tree.empty :=
  fun e => empty_no_place (e ▸ m)

theorem end_prefix_slot (le : w < A.length) (P : Stack) (m : (d,F) ∈ l)
    (y : Place (A.length+P.length+1) F B a G) (p q : ℕ) (H K : Forest) (c : Column) (R : Stack) :
    Origin w A (original w P l q H c R) (P ++ [l ++ [(p,K)]] ++ B) a G := by
  have mem : (shiftVal w 1 d,shift w 1 F) ∈ move w 1 l ++ (q,H)::c := by
    rw [move,mapCol_eq_map];exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,m,rfl⟩))
  refine Origin.enter _ mem ?_ (List.mem_append.mpr (.inl m)) y ?_
  · obtain ⟨X,Y,rfl⟩ := List.mem_iff_append.mp m
    right
    refine ⟨X,d,F,shift w 1 F,Y ++ [(p,K)],move w 1 Y ++ (q,H)::c,?_,?_,place_present y,shift_present _ (place_present y)⟩
    · rw [List.append_assoc,List.cons_append]
    simp only [move,mapCol_eq_map,List.map_append,List.map_cons,List.append_assoc,List.cons_append,shift]
  rw [show A.length+P.length+1 = (A ++ P ++ [l ++ [(p,K)]]).length by simp [Nat.add_assoc]] at y
  exact Origin.whole w (by simp;omega) y

/-- 递入的子问题只在本层原始末笔位置。 -/
def Ready (w : ℕ) (A : Stack) (H K : Forest) :=
  ∀ B a G, Place A.length K B a G → Origin w A H B a G

theorem inner_last (le : w < A.length) (k : Last w l p J q H c R)
    (e : Finish (A ++ P ++ [l ++ [(p,K)]]) J K)
    (ih : Finish (A ++ P ++ [l ++ [(p,K)]]) (project w H) K →
      Ready w (A ++ P ++ [l ++ [(p,K)]]) H K) :
    InnerCases w A (original w P l q H c R) P (l ++ [(p,K)]) := by
  intro d F B a G m y
  rcases List.mem_append.mp m with m|m
  · exact end_prefix_slot le _ m y p q H K c R
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
  have nz : F ≠ Tree.empty := place_present y
  have j : J ≠ Tree.empty := by
    rintro rfl
    rcases e with e|e
    · exact nz e
    exact nz (Protect.close_same e .empty)
  have t : q = shiftVal w 1 d ∧ project w H = J := by
    cases k with
    | found _ t =>
      obtain ⟨f,z⟩ := t.resolve_left (fun r => j r.2.2)
      exact ⟨f,z.project⟩
    | whole v r _ _ => rw [r];exact ⟨v,project_shift _ _⟩
  have h : H ≠ Tree.empty := by
    rintro rfl
    exact j t.2.symm
  have mem : (q,H) ∈ move w 1 l ++ (q,H)::c := by simp
  refine Origin.enter _ mem ?_ (List.mem_append.mpr (.inr List.mem_cons_self)) y ?_
  · exact .inr ⟨l,d,F,H,[],c,rfl,by rw [t.1],nz,h⟩
  rw [show A.length+P.length+1 = (A ++ P ++ [l ++ [(d,F)]]).length by simp [Nat.add_assoc]] at y
  exact ih (by rw [t.2];exact e) _ _ _ y

end R5Z.History
