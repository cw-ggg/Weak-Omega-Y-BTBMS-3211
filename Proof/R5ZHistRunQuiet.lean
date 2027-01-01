import R5ZHistRunSchedule
/-! 把宿主实际累计至多两裸逐槽传过移号、补链与末槽首遇。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {w d x y z i p q : ℕ} {a b c l : Column} {r : Row Key} {G H J K : Forest} {P R A : Stack}

theorem light_shift (l : w ≤ z) : Light (shiftVal w d x) (z+d) (move w d c) ↔ Light x z c := by
  have h := moved_inner d l c
  unfold PhysBT.row at h
  unfold Light
  simp only [h,moved_parent,moved_due,Option.map_eq_some_iff,(ker_shiftVal_strictMono w d).injective.eq_iff,
    exists_eq_right]
  have eq (Q : List Key) : fees w d Q ≤ two ↔ Q ≤ two := by
    rw [← not_lt,← not_lt,← fees_two w d,fees_lt,fees_two]
  simp only [eq]

theorem next_light (lt : x < z) (u : Light x z c) (n : nextMin z c = some a) : Light x (z+1) a := by
  intro i pay
  let Q := due (priceRow (z+1) a) i
  by_contra! big
  obtain ⟨v,m,rfl'⟩ := Option.map_eq_some_iff.mp pay
  have f := (List.getElem?_eq_some_iff.mp m).1
  have k : PhysBT.send (priceRow (z+1) a) Q = some x := by
    rw [index_eq,index_range (Q := Q) (cutQuery_noninc _ _) f]
    · exact pay
    · rw [reaches,if_pos (show two < Q from big)]
      exact (cutQuery_lt_succ _ (by rw [keys_length];exact f)).not_ge
    rw [reaches,if_pos (show two < Q from big)]
  obtain ⟨j,o,e⟩ := send_witness (cutQuery_noninc _ _) ((next_back n (cutQuery_noninc _ _) k).resolve_left lt.ne)
  exact big.not_ge (e.trans (u _ o))

theorem due_empty (h : r[i]? = some (p,relKey z H)) (e : due r i ≤ two) : H = Tree.empty := by
  by_contra ne
  have gt : Tree.empty < relKey z H := (relKey_lt_iff z Tree.empty H).mpr (Forest.empty_lt ne)
  obtain ⟨lt,k⟩ := List.getElem?_eq_some_iff.mp h
  have m : relKey z H ∈ due r i := by
    rw [due,cutQuery,keys,← List.map_take,← List.take_append_getElem lt,k,List.map_append,List.map_singleton,
      nu_append_singleton];simp [nuStep]
  have s : Noninc (due r i) := cutQuery_noninc _ _
  generalize due r i = Q at m e s
  cases Q with
  | nil => contradiction
  | cons a Q =>
    have t : relKey z H ≤ a := (List.mem_cons.mp m).elim (fun g => g.le) ((List.pairwise_cons.mp s).1 _)
    exact e.not_gt (List.Lex.rel (gt.trans_le t))

theorem light_prefix (h : Light x z (l ++ c)) : Light x z l := by
  intro i m
  obtain ⟨a,k,_⟩ := Option.map_eq_some_iff.mp m
  have y := (List.getElem?_eq_some_iff.mp k).1
  have pay : PhysBT.parent (priceRow z (l ++ c)) i = some x := by
    rw [priceRow,List.map_append,PhysBT.parent,List.getElem?_append_left (by exact y)];exact m
  have s := h _ pay
  rw [priceRow,List.map_append,due,cutQuery,keys_append,List.take_append_of_le_length
    (by rw [keys_length];exact y)] at s
  exact s

theorem last_light (lt : w < x) (size : x < z) (k : Last w l p J q H c R) (f : Finish A J K)
    (h : Light (x+1) (z+1) (move w 1 l ++ (q,H)::c)) : Light x z (l ++ [(p,K)]) := by
  have u : Light x z l := (light_shift (d := 1) (w := w) (lt.trans size).le).mp (by
    rw [shiftVal,if_pos lt.le];exact light_prefix h)
  intro i m
  have e : priceRow z (l ++ [(p,K)]) = priceRow z l ++ [(p,relKey z K)] := List.map_append
  rw [PhysBT.parent,e] at m
  rcases lt_or_ge i (priceRow z l).length with t|t
  · rw [List.getElem?_append_left t] at m
    rw [e,due,cutQuery,keys_append,List.take_append_of_le_length (by rw [keys_length];exact t)]
    exact u _ m
  rw [List.getElem?_append_right t] at m
  obtain ⟨a,y,r⟩ := Option.map_eq_some_iff.mp m
  have len := (List.getElem?_eq_some_iff.mp y).1
  have i0 : i = (priceRow z l).length := by simp only [List.length_singleton] at len;omega
  obtain rfl := (List.mem_singleton.mp (List.mem_of_getElem? y))
  have eq : p = x := r
  have ne : q = x+1 ∧ project w H = J := by
    cases k with
    | found _ a =>
      rcases a with ⟨_,t,_⟩|⟨a,y⟩
      · omega
      rw [a,eq,shiftVal,if_pos lt.le];exact ⟨rfl,y.project⟩
    | whole a t _ _ => rw [a,eq,shiftVal,if_pos lt.le,t,project_shift];simp
  let L := move w 1 l
  have g : (priceRow (z+1) (L ++ (q,H)::c))[L.length]? = some (q,relKey (z+1) H) := by
    simp [priceRow]
  have empty := due_empty g (h L.length (by change PhysBT.parent (priceRow _ (L ++ _)) _ = _;rw [PhysBT.parent,g,ne.1];rfl))
  have off : J = Tree.empty := ne.2.symm.trans (by rw [empty];rfl)
  have empty' : K = Tree.empty := f.elim (fun e => e.trans off) (fun y => Protect.close_same (off ▸ y) .empty)
  have s : Light (shiftVal w 1 x) (z+1) (move w 1 (l ++ [(p,K)])) := by
    rw [shiftVal,if_pos lt.le,move,mapCol_eq_map,List.map_append,List.map_singleton,eq,shiftVal,if_pos lt.le,empty']
    apply light_prefix (c := c)
    rw [empty,ne.1] at h
    rw [List.append_assoc,List.singleton_append]; rw [move,mapCol_eq_map] at h; exact h
  exact (light_shift (lt.trans size).le).mp s _ (by rw [PhysBT.parent,e,List.getElem?_append_right t,y];exact congrArg some r)

end R5Z.HistRun
