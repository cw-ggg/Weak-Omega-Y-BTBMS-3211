import R5ZFrontEqualFeeWidth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace R5ZFrontEqualFee
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
open R5Z.History
open R5Z.HistLocal (first_sorted)
open R5Z.HistRun R5Z.HistStart R5ZSelfPassBT R5ZFrontOrdinaryOrder
open R5ZFullBTPair (firstRow D pureH short first_key end_cursor hit_short first_mark small_ok is_pure)
variable {x k i j : ℕ} {a b c u v : Column} {s t : List Key} {R V : Stack} {E J K : Forest}
open R5ZSelfPacketBT (guarded)

/-- 从成功的实际纯口恢复原号为 0 的首双宿主串。 -/
theorem pure_input (ord : Noninc (tokens (priceRow 1 a)))
    (hit : pureTop 0 [] (forest [a]) = some s) : ∃ k u, a = start k u := by
  obtain ⟨_,_,h,_,c,_,pure,_,head,pay⟩ := R5ZStableProtectBT.pure_data hit
  cases head
  change (nu (firstBill 0 a)).head? = some h at pay
  rw [nu_of_noninc (first_sorted ord)] at pay
  obtain ⟨nz,e⟩ := of_decide_eq_true pure
  obtain ⟨k,r⟩ : ∃ k, h = D k := by
    cases d : degree h with
    | zero => rw [d] at e;exact (nz e).elim
    | succ k => rw [d] at e;exact ⟨k,e⟩
  subst h
  obtain (_|⟨⟨p,H⟩,u⟩) := a
  · contradiction
  cases p with
  | zero =>
    have eq : H = pureH 1 k := relKey_injective 1 ((Option.some.inj pay).trans
      (R5ZFullBTPair.pure_key 1 k).symm)
    exact ⟨k,u,by rw [eq]⟩
  | succ p => contradiction

theorem origin (run : pushTop E = some J) : ∃ k u, E = R5ZFrontOrdinaryOrder.original k u := by
  cases E with | node rows =>
  obtain (_|⟨(_|⟨_,_⟩),(_|⟨a,(_|⟨_,_⟩)⟩)⟩) := rows <;> try contradiction
  delta pushTop at run
  simp only [Tree.cols,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
    Option.pure_def,Option.some.injEq] at run
  obtain ⟨_,ok,_,hit,_⟩ := run
  delta chainOK lineOK at ok
  simp only [Bool.and_eq_true,List.zipIdx_singleton,List.all_cons,
    decide_eq_true_eq] at ok
  obtain ⟨k,u,rfl⟩ := pure_input ok.2.1.2 hit
  exact ⟨k,u,rfl⟩

/-- 最高遍给出下一根的纯口关闭。 -/
theorem next_closed (run : pushTop (R5ZFrontOrdinaryOrder.original k u) = some J) :
    pureTop 1 (firstRow k) (forest [copy 0 (start k u)]) = none := by
  obtain ⟨rfl,_⟩ := highest run
  delta pushTop at run
  simp only [Tree.cols,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
    Option.pure_def,Option.some.injEq,forest,Tree.node.injEq,List.cons.injEq] at run
  obtain ⟨_,_,_,_,_,_,_,⟨_,off⟩,_,p,e⟩ := run
  rw [p,e] at off;exact off

/-- 只需正向三遍。低接的输入形状排除了保护遍静止的可能。 -/
theorem forward_width (x : pushTop E = some J) (y : pushGuard J = some K)
    {L : Forest} (z : pushLow K = some L) : width L = 2 := by
  obtain ⟨k,u,rfl⟩ := origin x
  have off := next_closed x
  obtain ⟨rfl,small⟩ := highest x
  delta pushGuard at y
  simp only [Tree.cols,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
    Option.pure_def,Option.some.injEq] at y
  obtain ⟨_,ok,V,g,_,_,_,_,_,rfl,rfl⟩ := y
  delta chainOK lineOK at ok
  simp only [Bool.and_eq_true,List.zipIdx_cons,
    List.all_cons,decide_eq_true_eq] at ok
  rcases fixed_width ok.2.2.1.2 off small g with rfl|⟨c,len,_,rfl⟩
  · contradiction
  rw [low_rows z];exact len

end R5ZFrontEqualFee
