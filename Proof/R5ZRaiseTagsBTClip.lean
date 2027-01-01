import R5ZRaiseTagsBTWord

/-! 补回省帽的高首段。首材料在首个零父结束，切口不可能落在完整单裸区中。 -/
set_option maxHeartbeats 2400000
namespace R5ZRaiseTagsBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZBTMaterial hiding pair
open R5ZBTFirst (labels Last LC LL labels_cons labels_app labels_ne LC_eq LL_app LL_cons LC_cons
  gword_append prefix_col prefix_slot)
open R5WReselectReview (Cut)
variable {n p r : ℕ} {d F G : Forest} {cs ds bs ts : List Column} {c a : Column}
  {x y : Cut} {s : Stack}

def Clipped (F G : Forest) : Prop := gword F <+: gword G ∧
    (F = G ∨ (↑(0 : ℕ) : WithBot ℕ) ∈ labels F ∧ Last 1 F)

theorem clipped_word (F : Forest) (n : ℕ) : gword (safePrefix F n) = (gword F).take n := by
  rw [gword_eq_map_word,word_safePrefix,List.map_take,← gword_eq_map_word]

theorem Clipped.take (h : Clipped F G) : F = safePrefix G (gword F).length := by
  apply gword_injective;rw [clipped_word];exact List.prefix_iff_eq_take.mp h.1

theorem clipped (F : Forest) : Clipped (safePrefix F (spanBefore 1 (gword F))) F := by
  refine ⟨by rw [clipped_word];exact List.take_prefix _ _,?_⟩
  have v (w : List Atom) : w.take (spanBefore 1 w) = w ∨
      (↑(0 : ℕ) : WithBot ℕ) ∈ (w.take (spanBefore 1 w)).map R5Z.BT.parent := by
    induction w with
    | nil => exact .inl rfl
    | cons a w ih =>
      rw [show spanBefore 1 (a::w) = if R5ZSupportBT.old 1 a then 1 else spanBefore 1 w + 1 from rfl]
      split
      · next g =>
        obtain ⟨ne,lt⟩ := of_decide_eq_true g
        right;rw [List.take_succ_cons,List.take_zero,List.map_singleton,List.mem_singleton]
        generalize R5Z.BT.parent a = t at ne lt ⊢
        induction t using WithBot.recBotCoe with
        | bot => contradiction
        | coe i => have := WithBot.coe_lt_coe.mp lt;rw [show i = 0 by omega];rfl
      rw [List.take_succ_cons,List.map_cons]
      exact ih.imp (congrArg (a::·)) (List.mem_cons_of_mem _)
  rw [Last,labels,clipped_word]
  exact (v _).imp (fun e => gword_injective (by rw [clipped_word,e]))
    (fun k => ⟨k,R5ZBTFirst.span_last _ _⟩)

theorem Clipped.cancel (h : Clipped (.node (bs ++ cs)) (.node (bs ++ ds))) (nonempty : cs ≠ []) :
    Clipped (.node cs) (.node ds) := by
  obtain ⟨pre,eq|⟨m,l⟩⟩ := h
  · rw [List.append_cancel_left (Tree.node.inj eq)];exact ⟨List.prefix_rfl,.inl rfl⟩
  rw [gword_append,gword_append,List.prefix_append_right_inj] at pre
  rw [Last,labels_app] at l;rw [labels_app] at m
  refine ⟨pre,.inr ⟨?_,l.right⟩⟩
  have ne : labels (.node cs) ≠ [] := labels_ne.mpr nonempty
  exact (List.mem_append.mp m).resolve_left fun k => Nat.not_succ_le_zero _ (l _ _ rfl ne _ k)

theorem Clipped.whole (h : Clipped (.node cs) (.node (bs ++ ds)))
    (ok : (↑(0 : ℕ) : WithBot ℕ) ∉ labels (.node bs)) : ∃ ts, cs = bs ++ ts := by
  have pre : gword (Tree.node bs) <+: gword (Tree.node (bs ++ ds)) := by
    rw [gword_append];exact List.prefix_append _ _
  have p : gword (Tree.node bs) <+: gword (Tree.node cs) := by
    rcases List.prefix_or_prefix_of_prefix pre h.1 with k|k
    · exact k
    rcases h.2 with e|⟨m,_⟩
    · rw [e];exact pre
    exact (ok ((k.map R5Z.BT.parent).subset m)).elim
  obtain ⟨n,k⟩ := Nat.exists_eq_add_of_le p.length_le
  refine ⟨(safePrefix (Tree.node ds) n).cols,Tree.node.inj ?_⟩
  have r := h.take
  rw [k,← mu_eq_length_gword] at r
  rw [R5ZBTFirst.prefix_append];exact r

theorem no_zero_paint (q : 0 < p) (l : 0 < r) (cs : List Column) :
    (↑(0 : ℕ) : WithBot ℕ) ∉ labels (.node (paintAll r p cs)) := by
  induction cs with
  | nil => exact List.not_mem_nil
  | cons a cs ih =>
    change _ ∉ labels (.node (paint r p a :: paintAll r p cs))
    rw [labels_cons,List.mem_append,not_or];refine ⟨?_,ih⟩
    by_cases e : a = []
    · rw [e,paint_nil,bare,LC_cons];exact fun h => q.ne (WithBot.coe_injective (List.mem_singleton.mp h))
    have t : labels (Tree.map (push r) (.node [a])) = LC (paint r p a) := by
      rw [paint_ne e,Tree.map,treeMapCols_eq_map,List.map_singleton,labels_cons,show labels (.node []) = [] from rfl,List.append_nil]
    rw [← t,labels,gword_map,List.map_map]
    intro m
    obtain ⟨⟨i,j,z⟩,_,v⟩ := List.mem_map.mp m
    change z.map (push r) = ↑(0:ℕ) at v
    induction z using WithBot.recBotCoe with
    | bot => contradiction
    | coe x => have h : push r x = 0 := WithBot.coe_injective v;simp [push,shiftVal] at h;omega
end R5ZRaiseTagsBT
