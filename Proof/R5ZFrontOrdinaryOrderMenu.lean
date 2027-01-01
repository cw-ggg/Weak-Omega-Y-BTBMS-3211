import R5ZFrontOrdinaryOrderPass
/-! 从实际最高口、保护清单与实价前缀提取各次写入。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZFrontOrdinaryOrder
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5Z.PhysBT R5Z.BT
open R5Z.HistRun R5Z.HistStart R5ZSelfPassBT
open R5ZFullBTPair (firstRow pureH D pure_key first_key is_pure short lead)
open R5ZSelfPacketBT (guarded)
variable {x k : ℕ} {a b c u : Column} {s : List Key} {J : Forest} {R V : Stack}

abbrev start (k : ℕ) (u : Column) := (0,pureH 1 k)::u
abbrev copy (x : ℕ) := move x 1

theorem copied (e : highCopy x s R = some V) : V = R.map (copy x) := by
  delta highCopy at e
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
    Option.pure_def,Option.some.injEq] at e
  obtain ⟨_,h,_,_,_,_,rfl⟩ := e
  rw [h,R5Z.PhysBT.shift_cols];rfl

theorem highest (e : pushTop (forest [[],start k u]) = some J) :
    J = forest [[],firstRow k,copy 0 (start k u)] ∧ shallow [copy 0 (start k u)] := by
  delta pushTop at e
  simp only [Tree.cols,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
    Option.pure_def,Option.some.injEq] at e
  obtain ⟨_,t,s,h,V,v,_,⟨chain,_⟩,rfl⟩ := e
  have eq := copied v
  rw [eq,List.map_singleton] at chain ⊢
  have o : Noninc (tokens (priceRow 1 (start k u))) := by
    delta chainOK lineOK at t
    simp only [Bool.and_eq_true,List.zipIdx_singleton,List.all_cons,
      decide_eq_true_eq] at t
    exact t.2.1.2
  rw [start,R5ZStableInflate.pure_first o (R5ZFullBTPair.pos _ _),pure_key,if_pos (is_pure _)] at h
  cases h
  rw [lead]
  delta chainOK at chain
  delta shallow at chain ⊢
  simp only [Bool.and_eq_true,List.all_cons] at chain ⊢
  exact ⟨trivial,chain.1.2⟩

theorem charged_head (k : ℕ) (u : Column) :
    priceRow 2 (copy 0 (start k u)) = (1,D k)::priceRow 2 (copy 0 u) := by
  have shifted : shift 0 1 (pureH 1 k) = pureH 2 k := by
    simp only [shift,Tree.map,treeMapCols_eq_map,List.map_replicate,pureH,
      Bare.bar,treeMapCol_eq_map];rfl
  change (1,relKey 2 (shift 0 1 (pureH 1 k)))::_ = _
  rw [shifted,pure_key];rfl

theorem bill_le (f : KeyOK 1 s) (h : bill 1 s <+: priceRow 2 (copy 0 (start k u))) :
    amount (priceRow 1 (firstRow k)) ≤ s := by
  rw [charged_head] at h
  rw [first_key,amount]
  change nu [D k] ≤ _
  rw [nu_of_noninc (List.pairwise_singleton _ _)]
  cases s with
  | nil => exact (List.not_lt_nil _ f.2.1).elim
  | cons t l =>
    obtain rfl : t = D k := congrArg Prod.snd (List.cons_prefix_cons.mp h).1
    exact List.cons_le_cons _ (le_of_not_gt (List.not_lt_nil _))

theorem paid (f : KeyOK 1 s) (h : bill 1 s <+: priceRow 2 (copy 0 (start k u))) :
    R5Z.History.crown 1 (firstRow k) s [] <+: copy 0 (start k u) := by
  have stop : rest (priceRow 1 (firstRow k)) s = [] := by
    rw [rest];apply List.drop_eq_nil_of_le
    refine le_trans ?_ (cursor_mono _ (nu_noninc _) f.1 (bill_le f h))
    have eq := pos_amount (priceRow 1 (firstRow k)) []
    rw [List.append_nil] at eq;exact eq.ge
  rw [R5Z.History.crown,headColumn,reply,stop,List.append_nil]
  have pre : rebuild 2 (bill 1 s) <+: rebuild 2 (priceRow 2 (copy 0 (start k u))) := h.map _
  rw [rebuild_relative] at pre;exact pre

/-- 一次有效动作以后已有两列，后面的键若再试写便使本分支失败。 -/
theorem fee_action (e : putFee x b s R = some V) :
    V = R ∨ ∃ a, R = [a] ∧ bill x s <+: priceRow (x+1) a ∧
      V = [R5Z.History.crown x b s [],copy x a] := by
  delta putFee at e
  split at e
  · cases e;exact .inl rfl
  obtain (_|⟨a,_|⟨b',R⟩⟩) := R
  · contradiction
  · change (do
      guard (bill x s <+: priceRow (x+1) a)
      let V ← highCopy x s [a]
      let c := R5Z.History.crown x b s []
      guard (lineOK (x+1) c ∧ V.zipIdx.all (fun u => lineOK (x+2+u.2) u.1))
      return c :: V) = some V at e
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
      Option.pure_def,Option.some.injEq] at e
    obtain ⟨_,p,_,q,_,_,rfl⟩ := e
    exact .inr ⟨_,rfl,p,by rw [copied q,List.map_singleton]⟩
  contradiction

theorem menu_action (M : Menu) (e : M.foldr (fun s t => t.bind (putFee x b s))
    (some [a]) = some V) : V = [a] ∨ ∃ s ∈ M, bill x s <+: priceRow (x+1) a ∧
      V = [R5Z.History.crown x b s [],copy x a] := by
  induction M generalizing V with
  | nil => cases e;exact .inl rfl
  | cons s M ih =>
    rw [List.foldr_cons,Option.bind_eq_some_iff] at e
    obtain ⟨W,g,t⟩ := e
    rcases fee_action t with rfl|⟨c,rfl,m,rfl⟩
    · rcases ih g with h|⟨k,i,f,d⟩
      · exact .inl h
      exact .inr ⟨k,.tail _ i,f,d⟩
    rcases ih g with h|⟨_,_,_,h⟩
    · cases h;exact .inr ⟨_,.head _,m,rfl⟩
    cases h

theorem protected_rows (d : shallow [copy 0 (start k u)])
    (e : pushGuard (forest [[],firstRow k,copy 0 (start k u)]) = some J) :
    J = forest [[],firstRow k,copy 0 (start k u)] ∨
    ∃ c, c <+: copy 0 (start k u) ∧ J = forest [[],firstRow k,c,copy 1 (copy 0 (start k u))] := by
  delta pushGuard at e
  simp only [Tree.cols,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
    Option.pure_def,Option.some.injEq] at e
  obtain ⟨_,_,V,g,_,_,_,_,_,rfl,rfl⟩ := e
  delta putMenu at g
  rw [actual_keys d] at g
  rcases menu_action _ g with rfl|⟨_,m,h,rfl⟩
  · exact .inl rfl
  exact .inr ⟨_,paid (menu_ok m) h,rfl⟩

theorem low_rows (e : pushLow (forest [[],b,c,a]) = some J) :
    J = forest [[],b,c,lowColumn 2 c,copy 2 a] := by
  delta pushLow at e
  simp only [Tree.cols,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
    Option.pure_def,Option.some.injEq] at e
  obtain ⟨_,_,_,_,_,_,_,g,rfl⟩ := e
  rw [g];rfl

end R5ZFrontOrdinaryOrder
