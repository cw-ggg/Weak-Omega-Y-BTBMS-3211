import R5HighUpPoint

/-! 以原始价格键和当前格为输入，检验右切是否已经到达。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5HighPoint
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef Function
open R5HighAux.Old R5HighBody R5HighEvents R5HighUp.Window
open R5HighEmbed (encode digit_graph)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n r : ℕ} {J : Oracle K r B} {v : Env B}

abbrev args (j : Num B.V) (x : Obj B) (t : Time K B) (z : Obj B) :=
  Hist.cons (num B j) (Hist.cons x (R5HighBody.base t z))

theorem args_digits (j : Num B.V) (x : Obj B) (t : Time K B) (z : Obj B) :
    digits B t = args j x t z ∘ off K 2 := by
  funext a
  simp only [comp_apply,args,off,Hist.cons,R5HighBody.base,inputs,dif_pos a.isLt]

theorem graph (K : ℕ) : Def (Set.range slot) (fun B v =>
    R5HighEmbed.Graph true B (v ∘ off K (K+1)) (v ∘ off K 0)) :=
  R5HighEmbed.graph_def (Γ:=Set.range slot) true
    (u:=fun _ v => v ∘ off K (K+1)) (w:=fun _ v => v ∘ off K 0)
    (fun _ => slot_term _) (fun _ => slot_term _)

/-- 有限行号由语法给定。同行时比较完整的编码时刻。 -/
def due (a i : Fin (n+6)) (d : ℕ) : Code K r :=
  alt (Active.gate (a < i) fun _ => (pureCode K r (Def.top (Set.range slot))).choose)
    (Active.gate (a = i) fun _ =>
      (allVec ((pureCode K r (graph K)).choose.both
        (pureCode K r (pre_def (off K (d+(K+1))) (off K 0))).choose.neg).neg (K+1)).neg)

theorem someTime (p : Code K r) : (allVec p.neg (K+1)).neg.eval J v ↔
    ∃ s : Time K B, p.eval J (push s v) := by
  change ¬ (allVec p.neg (K+1)).eval J v ↔ _
  rw [allVec_eval,not_forall]
  exact exists_congr fun _ => not_not

theorem due_eval (a i : Fin (n+6)) {d : ℕ} {s t : Time K B}
    (l : digits B s = v ∘ off K 0) (h : digits B t = v ∘ off K d) :
    (due a i d).eval J v ↔ toLex (a,encode B K (toLex (s,true))) ≤ toLex (i,t) := by
  rw [due,alt_eval,Active.gate_eval,Active.gate_eval]
  simp only [(pureCode K r (Def.top (Set.range slot))).choose_spec,someTime,R5HighBody.both_eval]
  have w (u : Time K B) : digits B s = push u v ∘ off K (K+1) := by simpa using lift u s l
  have g (u : Time K B) : (pureCode K r (graph K)).choose.eval J (push u v) ↔
      encode B K (toLex (s,true)) = u := by
    rw [(pureCode K r (graph K)).choose_spec]
    simp only [R5HighEmbed.Graph,← w,← head,digits_inj.eq_iff,exists_eq_left]
  have q (u : Time K B) :
      (pureCode K r (pre_def (off K (d+(K+1))) (off K 0))).choose.neg.eval J (push u v) ↔ u ≤ t :=
    (not_congr (((pureCode K r (pre_def (off K (d+(K+1))) (off K 0))).choose_spec J _).trans
      (pre_iff (lift u t h) (head u v)))).trans not_lt
  simp only [g,q,exists_prop,exists_eq_left',Prod.Lex.le_iff,ofLex_toLex]
  tauto

theorem bareDef (K : ℕ) : Def (Set.range slot) (fun B v => ∃ j : Num B.V,
    num B j = v (K+1) ∧ digits B (Grid.bare K B j) = v ∘ off K 0) := by
  apply Def.exNum
  intro Y Δ π m j l
  refine Def.and (Def.eq l (m (slot_term _))) ?_
  have a (i : Fin (K+1)) : GraphOf Δ (fun B y => digits B (Grid.bare K B (j B y)) i) := by
    by_cases e : i = Fin.last K
    · simp only [digits,Grid.bare,comp_apply,ofLex_toLex,if_pos e]; exact l.graph
    simp only [digits,Grid.bare,comp_apply,ofLex_toLex,if_neg e]; exact zero_graph _
  exact (Def.finite (p:=fun i B y => digits B (Grid.bare K B (j B y)) i = π B y (off K 0 i))
    (fun i => (a i).eq (m (slot_term _)).graph)).congr fun _ _ => funext_iff.symm

def bareDue (i : Fin (n+6)) : Code K r :=
  alt (pureCode K r ((origin_graph _).eq (slot_term 0).graph)).choose
    (allVec ((pureCode K r (bareDef K)).choose.both (due 1 i (2+(K+1)))).neg (K+1)).neg

theorem bareDue_eval {live : R5HighPay.Price B.H (n+1) K → Prop}
    (u : (Grid.actual live).E) (j : Num B.V) (x z : Obj B) :
    (bareDue (ofLex u.val).1).eval J (args j x (ofLex u.val).2 z) ↔
      (Grid.actual live).bill (toLex (.inl j)) ≤ u.val := by
  let i := (ofLex u.val).1
  let t := (ofLex u.val).2
  let v := args j x t z
  have a (s : Time K B) : (pureCode K r (bareDef K)).choose.eval J (push s v) ↔
      Grid.bare K B j = s := by
    rw [(pureCode K r (bareDef K)).choose_spec,← head,show push s v (K+1) = num B j by change _ = v 0; simpa only [Nat.zero_add] using tail s v 0]
    have inj : Injective (num B) := OldInduction.old_inj B.H
    simp only [inj.eq_iff,digits_inj.eq_iff,exists_eq_left]
  have b (s : Time K B) := due_eval (J:=J) 1 i (head s v) (lift s t (args_digits j x t z))
  have c : (pureCode K r ((origin_graph _).eq (slot_term 0).graph)).choose.eval J v ↔
      (BareNumbers.numbers B.H).zero = j := by
    rw [(pureCode K r ((origin_graph _).eq (slot_term 0).graph)).choose_spec]
    exact (OldInduction.old_inj B.H).eq_iff
  change (bareDue i).eval J v ↔ _
  simp only [bareDue,alt_eval,c,someTime,R5HighBody.both_eval,a,b,exists_eq_left']
  by_cases e : (BareNumbers.numbers B.H).zero = j
  · subst j
    exact iff_of_true (.inl rfl) ((Grid.actual live).bill_free.le.trans ((Grid.actual live).bounds u).1)
  rw [or_iff_right e,(Grid.actual live).bill_active (q:=toLex (.inl j)) (Ne.symm e)]
  change _ ≤ toLex ((ofLex u.val).1,(ofLex u.val).2) ↔ _
  rw [Prod.mk.eta,toLex_ofLex]; rfl

end
end R5HighPoint
