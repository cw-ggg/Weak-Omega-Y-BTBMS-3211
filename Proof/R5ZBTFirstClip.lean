import R5ZBTFirstPrefix
set_option maxHeartbeats 1700000
namespace R5ZBTFirst
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {r p q i j k n : ℕ} {F G E T B d : Forest} {a b : Column} {c o : ColAddr}
  {cs ds : List Column} {x y : Cut}

theorem nativeKS (l : InL F) (ks : KS F) (h : F ≤ y.val.val) : Native F := by
  induction y using R5WEqualityWindow.orderF.wf.induction with
  | h y ih =>
    rcases h.eq_or_lt with e|lt
    · exact ⟨y,e⟩
    obtain ⟨n,H,g,b,t⟩ := cof_of_KS l ks _ (std_inL y.val.property) lt
    rw [R5PointAnchor.expand] at g
    obtain rfl := Option.some.inj g
    exact ih (R5PointAnchor.child y n) t b

theorem native_prefix (h : F = y.val.val) (n : ℕ) : Native (safePrefix F n) := by
  subst F;have l := std_inL y.val.property
  exact nativeKS (inL_safePrefix l n) (KS_safePrefix l (cof_of_KS l (KS_std y.val.property)) n) (safePrefix_le _ _)

theorem gword_append (cs ds : List Column) : gword (Tree.node (cs ++ ds)) = gword (.node cs) ++ gword (.node ds) := by
  rw [gword,gwordAt,gwordCols_append_E3];rfl

theorem prefix_append (cs : List Column) (F : Forest) (n : ℕ) :
    Tree.node (cs ++ (safePrefix F n).cols) = safePrefix (.node (cs ++ F.cols)) (mu (.node cs)+n) := by
  apply gword_injective
  have cut (F : Forest) (n : ℕ) : gword (safePrefix F n) = (gword F).take n := by
    rw [gword_eq_map_word,word_safePrefix,List.map_take,← gword_eq_map_word]
  rw [gword_append,node_cols,cut,cut,gword_append,node_cols,mu_eq_length_gword,List.take_length_add_append]

def clip (d : Forest) (n : ℕ) : Forest := .node (doubleRoot :: (safePrefix (.node d.cols.tail) n).cols)

theorem clipped (p : DoubleBlock d) (h : Admission x y d) (n : ℕ) :
    Supplied (clip d n) ∧ IsStd (adjoin x.val.val (clip d n)) ∧ best (clip d n) ≤ best d := by
  let F := Tree.node d.cols.tail
  obtain ⟨cs,e⟩ := p.start
  have t : d.cols = doubleRoot :: F.cols := by unfold F;rw [e,List.tail_cons];rfl
  have k : Tree.node ([doubleRoot] ++ F.cols) = d := by rw [List.singleton_append,← t,node_cols]
  have a : clip d n = safePrefix d (mu (.node [doubleRoot])+n) := by
    rw [← show Tree.node ([doubleRoot] ++ (safePrefix F n).cols) = clip d n from rfl,prefix_append,k]
  let A := x.val.val
  have eq : adjoin A (clip d n) = safePrefix (adjoin A d) (mu A + (mu (.node [doubleRoot])+n)) := by
    rw [adjoin,adjoin,a,shift,sp_map,prefix_append,mu_cols];rfl
  have v : Native (adjoin A (clip d n)) := by rw [eq];exact native_prefix h.2.2.symm _
  obtain ⟨z,w⟩ := v
  refine ⟨((R5ZBTAdmit.install_iff h.1 (cut_block p F t n)).mp ⟨z,w⟩).1,?_,by rw [a];exact best_prefix _ _⟩
  change IsStd (adjoin A (clip d n));rw [w];exact z.val.property

theorem span_last (r : ℕ) (w : List Atom) : Final r ((w.take (spanBefore r w)).map R5Z.BT.parent) := by
  induction w with
  | nil => simp [Final,Fresh]
  | cons a w ih =>
    have e : spanBefore r (a::w) = if old r a then 1 else spanBefore r w + 1 := rfl
    rw [e];split
    · rw [List.take_succ_cons,List.take_zero,List.map_singleton]
      rintro (_|⟨b,l⟩) t k n p m
      · contradiction
      exact (n (List.append_eq_nil_iff.mp (List.cons.inj k.symm).2).2).elim
    next z =>
      rw [List.take_succ_cons,List.map_cons]
      rintro (_|⟨b,l⟩) t k n p m
      · contradiction
      obtain ⟨rfl,g⟩ := List.cons.inj k
      rcases List.mem_cons.mp m with u|u
      · exact le_of_not_gt (fun y => z (decide_eq_true (by rw [← u];exact ⟨WithBot.coe_ne_bot,WithBot.coe_lt_coe.mpr y⟩)))
      exact ih _ _ g n _ u

abbrev endAt (d : Forest) := spanBefore 1 (gword (.node d.cols.tail))
abbrev kept (d : Forest) := safePrefix (.node d.cols.tail) (endAt d)

theorem kept_last (d : Forest) : Last 1 (kept d) := by
  rw [Last,labels,kept,gword_eq_map_word,word_safePrefix,List.map_take,← gword_eq_map_word];exact span_last _ _

theorem Last.shifted (m : Last 1 F) (l : 0 < r) : Last r (shift 1 (r-1) F) := by
  rw [Last,labels,gword_shift,List.map_map]
  have eq : R5Z.BT.parent ∘ GAtom.map (shiftVal 1 (r-1)) = WithBot.map (shiftVal 1 (r-1)) ∘ R5Z.BT.parent := rfl
  rw [eq,← List.map_map]
  rintro u v h z p g
  obtain ⟨a,b,e,rfl,rfl⟩ := List.map_eq_append_iff.mp h
  obtain ⟨x,f,y⟩ := List.mem_map.mp g
  induction x using WithBot.recBotCoe with
  | bot => contradiction
  | coe q =>
    have k := m _ _ e (by simpa using z) _ f
    have y' : shiftVal 1 (r-1) q = p := WithBot.coe_injective y
    rw [shiftVal,if_pos k] at y';omega
end R5ZBTFirst
