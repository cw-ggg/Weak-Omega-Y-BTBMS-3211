import R5ZBareNativeTransfer
/-! 真实正支的一位错位等秩。相同宽度覆盖其普通下降子树。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZBareNative
open R5ZChain.HZY R5Series R5PointAnchor
open R5TriProbe (R)
open R5WReselectReview (Cut)
open OmegaY.PTO (rho)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open scoped Ordinal
noncomputable section

theorem clean (t n : ℕ) : Ready (code (child (V t) n)).columns := by
  rw [next]
  have s : Ready J0.columns := ready.more (by simp [clear_duo])
  apply s.more
  intro c m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact clear_seam _ _

theorem link (t n : ℕ) : Link (code (child (V (t+1)) n)).columns (3+n) := by
  induction n with
  | zero =>
    rw [next,List.range_zero,List.map_nil,List.append_nil]
    apply Link.stop (by decide)
    rw [J0,TBMS.Native.Expr.columns,List.getElem?_append_right width.le,width];rfl
  | succ n ih =>
    rw [more]
    apply Link.follow (by omega) _ (seam_flat (t+1) n) (seam_first t n) (ih.more _)
    have l : (code (child (V (t+1)) n)).columns.length = 3+n := by
      rw [next,List.length_append,List.length_map,List.length_range,three]
    rw [List.getElem?_append_right (by omega),l,show 3+(n+1)-1-(3+n) = 0 by omega];rfl

theorem fixed (t : ℕ) : ω ^ R (V (t+1)) = R (V (t+1)) := by
  apply fixed_of_growth (vLive _)
  intro n
  apply payoff (clean _ _)
  apply (link t n).back (seam_first t n)
  rw [TBMS.Native.Expr.columns,more]

theorem crown : let r := wt 0 ((board Y).take 3)
    ω ^ r = r ∧ r < R A := by
  let v : GeneratedExpr := ⟨_,Y.property.take 3⟩
  have e : v.val.val = [1,3,4] := by change Y.val.val.take 3 = _;rw [digits];rfl
  have q : R5Z.Letter.NoTwo v.val := by
    refine ⟨by rw [OmegaY.Normalization.Scale.len,e];decide,?_,?_⟩ <;> rw [e] <;> decide
  have p := (q.epsilon v.property).2
  have w : (board Y).take 3 = board v := (OmegaY.Normalization.Scale.code_take _ _).symm
  obtain ⟨s,f,g⟩ := Zero.anchor
  rw [w,core,←g.equal]
  exact ⟨by rw [←OmegaY.Normalization.generated_rank];exact p,
    by rw [R5ZChain.compare,e,f];decide⟩

theorem base_lt (n : ℕ) : R A < R (V (n+2)) := by
  obtain ⟨s,w,p,_⟩ := peak
  let v : Setup (board s) := ⟨w,p⟩
  rw [←stair_rank v n,←w.base]
  have b := wt_take (d:=2) (A:=S v (n+1)) (m:=6) (by decide) (by rw [S_width];omega)
  rw [S,term_cut _ _ (by decide)] at b;exact b

theorem equal_child (n : ℕ) : rho (OmegaY.PTO.child Y (n+1)) = R (V (n+2)) := by
  obtain ⟨p,g⟩ := native_weight
  have a : Attached (board Y) 0 3 := by
    apply R5Z.Roots.attached (x:=Y) (by rw [R5Z.Roots.raw,digits,R5Global.Atom];decide) (by decide)
    intro i;have u : Y.val.val[3]? = some 2 := by rw [digits];rfl
    rw [List.getElem?_eq_getElem i] at u;exact Option.some.inj u
  have w : (board Y).n = 9 := by rw [board,OmegaY.Normalization.Scale.code_n,OmegaY.Normalization.Scale.len,digits];rfl
  rw [←core,native _ w p,wt_power (cross_zero _ _) (by decide : 0 < 3) (a.next p (by decide) _),
    term_cut _ _ (by decide),g]
  exact R5TriAnchor.attach_fixed crown.1 (fixed _) (crown.2.trans (base_lt _))

/-! 在裸尾的第一正支内定位。D[0] 正是 Q₀，之后保留完整的双裸附高。 -/
theorem positive : R5ZHZYBare.A 1 = R5ZChain.HZY.U := by
  apply code_inj
  rw [R5ZHZYBare.code_succ,code,R5ZHZYBare.rawA,code,R5ZChain.Path.exact_term,
    R5ZCheck.Chain.encoded,R5ZFullPairRank.array,R4Validity.enc_node];rfl

theorem origin : child R5ZChain.HZY.D 0 = R5ZHZYBare.Q 0 := by
  apply code_inj;apply next_code
  rw [code,double_eq,R5ZHZYBare.codeQ,R5ZHZYBare.middle,R5ZHZYBare.tip_enc,code,R5ZHZYBare.rawA]
  simp only [doubleRaw,headD,R5ZHZYBare.stack_succ,R5ZHZYBare.stack_zero,R5ZFullPairRank.array,
    R4Validity.enc_node,R4Validity.col,R4Validity.cell,R4Validity.enc_empty,List.map_cons,List.map_nil]
  decide +kernel

theorem from_pos : R5ZChain.Path.step (R5ZHZYBare.A 1)
    (route ++ [1] ++ trail) = X := by rw [positive];rfl

theorem from_mid : R5ZChain.Path.step (R5ZHZYBare.Q 0) trail.tail = X := by rw [←origin];rfl

theorem under_mid : R X < R (R5ZHZYBare.Q 0) := by
  apply (R5TriProbe.compare _ _).mpr
  apply (R4Validity.lt_iff _ _).mp
  rw [←code,←code,seed,R5ZHZYBare.codeQ,R5ZHZYBare.middle,R5ZHZYBare.tip_enc,
    J0,code,code,R5ZHZYBare.rawA,A,R5ZChain.RankBridge.baseX,R5ZChain.Path.raw,R5ZCheck.Chain.encoded]
  simp only [R5ZHZYBare.stack_succ,R5ZHZYBare.stack_zero,R5ZFullPairRank.array,
    R4Validity.enc_node,R4Validity.col,R4Validity.cell,R4Validity.enc_empty,List.map_cons,List.map_nil]
  unfold TBMS.Native.ExprLt;decide +kernel

theorem family (n : ℕ) :
    (code (V (n+2))) = J0.snoc (band 3 (n+3)) ∧
    R A < R (V (n+2)) ∧ R (V (n+2)) = rho (OmegaY.PTO.child Y (n+1)) ∧
    R (V (n+2)) < R X ∧ R X < rho (R5ZFullPairRank.y false 1) ∧
    R5ZBareSchedule.Fits (V (n+2)) 5 ∧ R5ZFan.leaf (V (n+2)).val.val :=
  ⟨row _,base_lt n,(equal_child n).symm,smaller live.ne _,strict,branch_fit _,
    (R5ZFan.leaf_iff _).mpr (fixed _)⟩

theorem subtree (x : Cut) (h : R x ≤ R X) :
    R5ZBareSchedule.Physical x ∧ R5ZBareSchedule.Fits x 5 := by
  have a := h.trans_lt strict
  exact ⟨R5ZBareSchedule.physical.mpr (a.trans (R5ZBareSchedule.full_lower _)),
    R5ZBareSchedule.from_branch a⟩

/-- 普通森林按零基父号写。第三列双根，第四列的全部头共同指向第三列。 -/
def front (n : ℕ) : List BTBMS.Column :=
  [[],[headD],[(0,.empty),(0,.empty)],List.replicate (n+1) (2,.empty)]

theorem row_word (n : ℕ) : (V n).val.val = .node (front n) := by
  apply R4Validity.enc_injective
  rw [←code,row,J0,code,A,R5ZChain.RankBridge.baseX,R5ZChain.Path.raw,R5ZCheck.Chain.encoded]
  simp only [front,headD,R4Validity.enc_node,R4Validity.col,R4Validity.cell,R4Validity.enc_empty,
    List.map_cons,List.map_nil,List.map_replicate];rfl

open R5Z.Phys in
theorem extensions (n : ℕ) (x : Cut) (e : front n <+: x.val.val.cols) :
    R (V n) ≤ R x ∧ R x < R (V (n+1)) ∧ R5ZBareSchedule.Fits x 5 := by
  have h : BTBMS.Tree.node x.val.val.cols = x.val.val := by cases x.val.val;rfl
  have b : R (V n) ≤ R x ∧ R x < R (V (n+1)) := by
    rw [←not_lt,R5TriProbe.compare,R5TriProbe.compare,not_lt,row_word,row_word]
    rw [←h,board_le,board_lt]
    obtain ⟨u,f⟩ := e
    rw [←f]
    have a := R5ZBareReverse.cylinder (a:=[[],[headD],[(0,.empty),(0,.empty)]])
      (p:=List.replicate (n+1) (2,.empty)) (b:=front n ++ u) |>.mp (List.prefix_append _ _)
    refine ⟨a.1,?_⟩
    change board (front n ++ u) < board [[],[headD],[(0,.empty),(0,.empty)],_]
    simp only [front,R5Z.Phys.board,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
    apply List.Lex.cons;apply List.Lex.cons;apply List.Lex.cons
    apply List.Lex.rel
    rw [tokens,tokens,List.replicate_succ' (n:=n+1),List.map_append]
    conv => lhs; rw [←List.append_nil (List.map toLex _)]
    apply R5ZHZYBare.prepend_lt;exact List.nil_lt_cons ..
  exact ⟨b.1,b.2,(branch_fit _).earlier b.2⟩
end
end R5ZBareNative
