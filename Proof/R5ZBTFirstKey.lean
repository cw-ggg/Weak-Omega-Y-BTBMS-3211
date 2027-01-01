import R5ZBTFirstEnd
set_option maxHeartbeats 1700000
namespace R5ZBTFirst
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {r p q i j k n : ℕ} {F G E T B d : Forest} {a b : Column} {c o : ColAddr}
  {cs ds : List Column} {x y : Cut}

/-! 把唯一可能的过早末父提高到 r。弱序保留，内部返回由长度严格分离。 -/
abbrev sub (r : ℕ) (F : Forest) := F.map (·-r)
abbrev back (r : ℕ) (F : Forest) := shift 0 r (sub r F)

theorem take_all {w : List Atom} (h : Final r (w.map R5Z.BT.parent)) :
    w.take (spanBefore r w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have e : spanBefore r (a::w) = if old r a then 1 else spanBefore r w + 1 := rfl
    rw [e];split
    · next z =>
        have t : w = [] := by
          by_contra n
          have m := h [R5Z.BT.parent a] (w.map R5Z.BT.parent) rfl (by simpa)
          obtain ⟨v,l⟩ := of_decide_eq_true z
          generalize R5Z.BT.parent a = b at m v l
          induction b using WithBot.recBotCoe with
          | bot => contradiction
          | coe i => exact (WithBot.coe_lt_coe.mp l).not_ge (m i (.head _))
        rw [t];rfl
    rw [List.take_succ_cons,ih h.tail]

theorem Last.remove (h : Last r F) : removeBase r F = sub r F := by
  apply gword_injective;rw [word_remove,shrink,take_all h,sub,gword_map]

theorem Last.le (h : Last r F) : F ≤ back r F := remove_le.mp h.remove.le

theorem Last.pull (h : Last r F) (l : F ≤ back r G) : sub r F ≤ sub r G := by
  rw [← h.remove,remove_le];exact l

theorem back_fix (h : Fresh r (labels F)) : back r F = F := by
  apply gword_injective;rw [back,shift,sub,treeMap_map,gword_map]
  conv_rhs => rw [← List.map_id (gword F)]
  apply List.map_congr_left
  rintro ⟨i,j,p⟩ m
  induction p using WithBot.recBotCoe with
  | bot => rfl
  | coe p =>
    have l : r ≤ p := h p (List.mem_map_of_mem m)
    change (i,j,((↑(shiftVal 0 r (p-r))) : WithBot ℕ)) = (i,j,↑p)
    simp [shiftVal,Nat.sub_add_cancel l]

abbrev Code := Bool ×ₗ ℕ
abbrev tag (i : ℕ) : ℕ → Code := relLabel i
abbrev clamp (r : ℕ) (p : Code) := max (toLex (false,r)) p

theorem tag_le (h : r ≤ p) : toLex (false,r) ≤ tag (i+r) p := by
  unfold tag relLabel;split
  · exact Prod.Lex.le_iff.mpr (.inr ⟨rfl,h⟩)
  exact Prod.Lex.le_iff.mpr (.inl (by change false < true;decide))

theorem back_tag (r i : ℕ) (h : 0 < i) :
    tag (i+r) ∘ (shiftVal 0 r ∘ (·-r)) = clamp r ∘ tag (i+r) := by
  funext p
  simp only [Function.comp_apply,shiftVal,Nat.zero_le,if_true,clamp]
  by_cases l : r ≤ p
  · rw [Nat.sub_add_cancel l,max_eq_right (tag_le l)]
  rw [max_eq_left,show p-r+r = r by omega]
  · unfold tag relLabel;rw [if_pos (by omega)];rfl
  unfold tag relLabel;rw [if_pos (by omega)]
  exact Prod.Lex.le_iff.mpr (.inr ⟨rfl,by change p ≤ r;omega⟩)

theorem amap_le (r : ℕ) (z : GAtom Code) : z ≤ GAtom.map (clamp r) z := by
  obtain ⟨a,b,p⟩ := z
  apply Prod.Lex.le_iff.mpr;right;refine ⟨rfl,Prod.Lex.le_iff.mpr (.inr ⟨rfl,?_⟩)⟩
  change p ≤ p.map (clamp r)
  induction p using WithBot.recBotCoe with
  | bot => exact le_rfl
  | coe p => exact WithBot.coe_le_coe.mpr (le_max_right _ _)

theorem amap_mono (r : ℕ) : Monotone (GAtom.map (clamp r)) := by
  intro a b h
  obtain ⟨i,j,p⟩ := a;obtain ⟨k,l,q⟩ := b
  have m : Monotone (fun x : WithBot Code => x.map (clamp r)) := by
    intro x y h
    induction x using WithBot.recBotCoe <;> induction y using WithBot.recBotCoe
    · exact le_rfl
    · exact bot_le
    · exact (WithBot.not_coe_le_bot _ h).elim
    exact WithBot.coe_le_coe.mpr (max_le_max le_rfl (WithBot.coe_le_coe.mp h))
  apply Prod.Lex.le_iff.mpr
  rcases Prod.Lex.le_iff.mp h with l|⟨e,g⟩
  · exact .inl l
  right;refine ⟨e,Prod.Lex.le_iff.mpr ?_⟩
  rcases Prod.Lex.le_iff.mp g with l|⟨f,y⟩
  · exact .inl l
  exact .inr ⟨f,m y⟩

theorem fix_atom {z : Atom} (m : Fresh r [R5Z.BT.parent z]) :
    GAtom.map (clamp r) (GAtom.map (tag (i+r)) z) = GAtom.map (tag (i+r)) z := by
  obtain ⟨a,b,p⟩ := z
  induction p using WithBot.recBotCoe with
  | bot => rfl
  | coe p =>
    change (a,b,((↑(clamp r (tag (i+r) p))) : WithBot Code)) = (a,b,↑(tag (i+r) p))
    rw [clamp,max_eq_right (tag_le (m p (.head _)))]

theorem clamp_le {w : List Atom} {v : List (GAtom Code)} (m : Final r (w.map R5Z.BT.parent))
    (l : w.map (GAtom.map (tag (i+r))) < v) :
    (w.map (GAtom.map (tag (i+r)))).map (GAtom.map (clamp r)) ≤ v.map (GAtom.map (clamp r)) := by
  induction w generalizing v with
  | nil => exact le_of_not_gt (List.not_lt_nil _)
  | cons a w ih =>
    cases v with
    | nil => exact (List.not_lt_nil _ l).elim
    | cons b v =>
      rw [List.map_cons,List.map_cons,List.map_cons]
      rcases List.cons_lt_cons_iff.mp l with t|⟨rfl,t⟩
      · by_cases n : w = []
        · rw [n,List.map_nil,List.map_nil];exact cons_more (amap_mono r t.le)
        rw [fix_atom (m [_] (w.map R5Z.BT.parent) rfl (by simpa))]
        exact le_of_lt (List.Lex.rel (t.trans_le (amap_le _ _)))
      exact List.cons_le_cons _ (ih m.tail t)

theorem back_word (r i : ℕ) (h : 0 < i) (F : Forest) :
    @gword Code (relKey (i+r) (back r F)) =
      ((gword F).map (GAtom.map (tag (i+r)))).map (GAtom.map (clamp r)) := by
  change gword (Tree.map (tag (i+r)) (back r F)) = _
  rw [back,shift,sub,treeMap_map,treeMap_map,Function.comp_assoc,back_tag r i h,gword_map,List.map_map]
  apply List.map_congr_left;intro a _
  obtain ⟨b,c,p⟩ := a;induction p using WithBot.recBotCoe <;> rfl

theorem Last.key (m : Last r F) (l : relKey (i+r) F < relKey (j+r) G)
    (u : 0 < i) (v : 0 < j) (s : mu F < mu G) : relKey i (sub r F) < relKey j (sub r G) := by
  apply (kappa_strictMono 0 r 1).lt_iff_lt.mp
  rw [← relKey_shift _ _ _ _ (Nat.zero_le i),← relKey_shift _ _ _ _ (Nat.zero_le j),one_mul]
  change relKey (i+r) (back r F) < relKey (j+r) (back r G)
  rw [spx_key_lt_iff,back_word _ _ u,back_word _ _ v]
  have z := (spx_key_lt_iff _ _).mp l
  change gword (Tree.map (tag (i+r)) F) < gword (Tree.map (tag (j+r)) G) at z
  rw [gword_map,gword_map] at z
  refine lt_of_le_of_ne (clamp_le m z) ?_
  intro e;have g := congrArg List.length e
  simp only [List.length_map,← mu_eq_length_gword] at g;omega
end R5ZBTFirst
