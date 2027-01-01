import R5ZStableCrownBTOrder
set_option maxHeartbeats 1800000
namespace R5ZStableCrownBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5ZStableInflate
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {d D W V J H K : Forest} {s : List Key} {R P T B : Stack} {a c l : Column} {z p q x : ℕ}
open R5ZStableBT (decodeHead stable decode_std)
open R5Z.HistPending (Table tableTotal)
variable {A U : Stack} {b : Column} {L : List Patch} {M : Menu}

def Legal (z : ℕ) (D : Forest) : Prop := Fit z D ∧ Orderly z D ∧ Ranked z D.cols

theorem Legal.part (h : Legal z D) (sub : P ++ V.cols <+: D.cols) : Legal (z+P.length) V := by
  obtain ⟨f,o,r⟩ := h
  refine ⟨?_,o.part sub,ranked_drop (ranked_prefix r sub)⟩
  obtain ⟨T,e⟩ := sub
  rw [← unpack D,← e,fit_append] at f
  have t := (fit_append.mp f.1).2
  rw [unpack] at t;exact t

theorem Legal.move_iff {n : ℕ} (h : x ≤ z) : Legal (z+n) (shift x n W) ↔ Legal z W := by
  rw [Legal,Legal,fit_shift h,PhysBT.shift_cols]
  exact and_congr_right fun _ => and_congr ⟨Orderly.back h,fun a => shift_order h a _⟩
    ⟨ranked_unmove h,fun a => ranked_move h a _⟩

/-- 整个根外余段的所有付款均避开 x，首列已退出。 -/
def Outside (x : ℕ) (W : Forest) : Prop :=
  (∀ c T, W.cols = c::T → ∀ p, paysFirst c p → p < x) ∧
  ∀ B c H, Place (x+1) W B c H → ∀ Y, (x,Y) ∉ c

theorem split_body (h : Legal (x+1) (forest R)) :
    let D := PhysBT.body x R
    Legal (x+1) D ∧ ∃! W, R = D.cols ++ (shift (x+1) D.cols.length W).cols ∧
      Legal (x+1) W ∧ Outside x W := by
  let D := PhysBT.body x R
  obtain ⟨T,e⟩ := show D.cols <+: R from List.takeWhile_prefix _
  have off : ∀ c U, T = c::U → ∀ p, paysFirst c p → p < x := by
    intro c U g p f
    subst T
    have le : D.cols.length < R.length := by
      conv_rhs => rw [← e,List.length_append,List.length_cons]
      omega
    have t := stopped (R:=R) (f:=PhysBT.below x) le
    have m : R[D.cols.length]? = some c := by rw [← e,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
    change PhysBT.below x R[D.cols.length] ≠ true at t
    rw [(List.getElem?_eq_some_iff.mp m).2] at t
    cases c with
    | nil => contradiction
    | cons v c => rw [← Option.some.inj f];exact lt_of_not_ge (fun l => t (decide_eq_true l))
  obtain ⟨W,w⟩ := h.2.1.borders.replace h.1.1 (P:=D.cols) e.symm
    (fun c U g p f => (off c U g p f).le)
  have eq := List.append_cancel_left (e.trans w)
  refine ⟨h.part (P:=[]) (V:=D) ⟨T,e⟩,W,⟨w,(Legal.move_iff le_rfl).mp
    (h.part (P:=D.cols) (V:=shift (x+1) D.cols.length W) ⟨[],by rw [List.append_nil];exact w.symm⟩),?_,?_⟩,
    fun _ t => shift_inj _ _ (cols_inj (List.append_cancel_left (t.1.symm.trans w)))⟩
  · intro c U m p f
    rw [PhysBT.shift_cols,m,List.map_cons] at eq
    have l := off _ _ eq _ ((first_moved _ _).mpr f)
    rw [shiftVal] at l;split at l <;> omega
  intro B c H v Y pay
  have shifted := v.moveMany (show x+1 ≤ x+1 from le_rfl) D.cols.length
  rw [show shift (x+1) D.cols.length W = forest T from cols_inj eq.symm] at shifted
  have form := (Legal.part h (P:=D.cols) (V:=forest T) ⟨[],by rw [List.append_nil];exact e⟩).1
  cases T with
  | nil => exact empty_no_place shifted
  | cons a T =>
    obtain ⟨u,l,rfl⟩ := List.exists_cons_of_ne_nil (fit_cons.mp form).1.live
    have p := off _ _ rfl u.1 rfl
    have g := h.2.1 _ _ _ e.symm u.1 rfl _ _ _ shifted x (shift (x+1) D.cols.length Y) (by
      rw [move,mapCol_eq_map]
      exact List.mem_map.mpr ⟨_,pay,Prod.ext (by simp [shiftVal]) rfl⟩)
    omega

/-- 改写后的实底体只要还在本根下，外段接回不会引入同胞冲突。 -/
theorem join_body (v : Legal (x+1) V) (w : Legal (x+1) W) (out : Outside x W)
    (live : ∀ c ∈ V.cols, PhysBT.below x c = true) :
    let T := V.cols ++ (shift (x+1) V.cols.length W).cols
    Legal (x+1) (forest T) ∧ PhysBT.body x T = V := by
  have m := (Legal.move_iff (n:=V.cols.length) le_rfl).mpr w
  refine ⟨⟨fit_append.mpr ⟨by rw [unpack];exact v.1,by rw [unpack];exact m.1⟩,
    orderAppend v.2.1 w.2.1 ?_,ranks_concat v.2.2 m.2.2 ?_⟩,?_⟩
  · intro P c T e p f
    exact Nat.succ_le_succ (first_ge (live _ (by rw [e];simp)) f)
  · intro P c T e p f B b U t y
    rw [PhysBT.shift_cols] at t
    obtain ⟨Q,a,S,g,rfl,rfl,rfl⟩ := split_map t
    obtain ⟨q,j,rfl⟩ := first_mapped y
    have lo := first_ge (live _ (by rw [e];simp)) f
    have hi := first_lt (row_at v.1.2 e).1 f
    have r : q = x := by
      rw [shiftVal,e,List.length_append,List.length_cons] at hi
      rw [shiftVal] at lo;split at hi <;> split at lo <;> omega
    subst q
    obtain ⟨u,l,rfl⟩ := Option.map_eq_some_iff.mp j
    have pl : Place (u.1+1) W Q a (PhysBT.body (u.1+1+Q.length) S) := by
      rw [← unpack W,g];exact here _ _ _ _
    exact (out.2 _ _ _ pl u.2 (List.mem_of_mem_head? (by rw [l];simp))).elim
  rw [PhysBT.body,List.takeWhile_append_of_pos live,PhysBT.shift_cols]
  have e : (W.cols.map (move (x+1) V.cols.length)).takeWhile (PhysBT.below x) = [] := by
    cases g : W.cols with
    | nil => rfl
    | cons c T =>
      have n := w.1
      rw [← unpack W,g] at n
      obtain ⟨u,l,rfl⟩ := List.exists_cons_of_ne_nil (fit_cons.mp n).1.live
      have lt := out.1 _ _ g u.1 rfl
      rw [List.map_cons,List.takeWhile_cons,if_neg]
      simp [move,mapCol_eq_map,PhysBT.below,shiftVal,lt.not_ge,lt.not_gt]
  rw [e,List.append_nil];exact unpack _

theorem reach_live (start : Start A b D) (en : Entrance A b D) (legal : Legal (A.length+1) D)
    (live : ∀ c ∈ D.cols, PhysBT.below A.length c = true) (r : Reach A b D M V) :
    ∀ c ∈ V.cols, PhysBT.below A.length c = true := by
  induction r with
  | start => exact live
  | skip _ _ ih => exact ih
  | @write t K y w ih =>
    obtain ⟨o,e,_,_⟩ := y.state start en legal.2.2 legal.2.1
    obtain ⟨ch,_,_⟩ := e.advance start.host o w
    have n := (w.step start.host o ch).2.2
    have sc := high_result w.key.1 (w.read.formed o.fit.1) (w.read_band o.fit.2) w.close n.2
    intro c m
    rcases List.mem_append.mp m with m|m
    · exact high_below sc _ m
    rw [PhysBT.shift_cols] at m
    obtain ⟨a,g,rfl⟩ := List.mem_map.mp m
    have prior := ih (move (A.length+1) (t.cut A.length b).length a)
      (by rw [w.tail,PhysBT.shift_cols];exact List.mem_append.mpr (.inr (List.mem_map_of_mem g)))
    cases a with
    | nil => contradiction
    | cons u l =>
      change decide (A.length ≤ shiftVal (A.length+1) _ u.1) = true at prior ⊢
      rw [decide_eq_true_eq,shiftVal] at prior ⊢
      split <;> split at prior <;> omega

theorem reach_end (r : Reach A b D M V) (run : exec A b M V = some L) :
    Reach A b D [] (finalBody A.length V L) := by
  induction M generalizing L V with
  | nil => obtain rfl := Option.some.inj run;exact r
  | cons s M ih =>
    rcases exec_cons run with ⟨t,y⟩|⟨t,T,rfl,h,y⟩
    · exact ih (.skip r t) y
    obtain ⟨rfl,rfl,w⟩ := tick_write h
    have a := ih (.write r w) y
    exact a

/-- 在完整余表上执行一根静态表保护逆遍，所有可达前缀的外段均可重接。 -/
theorem rejoin (old : Legal (A.length+1) (forest R))
    (st : Start A b (PhysBT.body A.length R)) (en : Entrance A b (PhysBT.body A.length R))
    (tab : ∀ s ∈ menu A.length (PhysBT.body A.length R), Table (A ++ [b]) (PhysBT.body A.length R) s) :
    let D := PhysBT.body A.length R
    ∃! W, R = D.cols ++ (shift (A.length+1) D.cols.length W).cols ∧
      Legal (A.length+1) W ∧ Outside A.length W ∧
      (∀ M V, Reach A b D M V → let T := V.cols ++ (shift (A.length+1) V.cols.length W).cols
        Legal (A.length+1) (forest T) ∧ PhysBT.body A.length T = V) ∧
      ∃! L, execute A b D = some L ∧ Finished A b D L ∧ Reach A b D [] (finalBody A.length D L) := by
  obtain ⟨u,W,⟨e,w,o⟩,uniq⟩ := split_body old
  obtain ⟨L,g,t⟩ := tableTotal st en u.2.2 u.2.1 tab
  refine ⟨W,⟨e,w,o,?_,L,⟨g,t,reach_end .start g⟩,fun _ y => Option.some.inj (y.1.symm.trans g)⟩,
    fun _ y => uniq _ ⟨y.1,y.2.1,y.2.2.1⟩⟩
  intro M V r
  obtain ⟨v,_,rank,ord,_⟩ := r.state st en u.2.2 u.2.1
  exact join_body ⟨v.fit,ord,rank⟩ w o (reach_live st en u (List.all_eq_true.mp List.all_takeWhile) r)

theorem legal_tail (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (step : RootTop (decodeHead d) J) (e : J.cols.tail = P ++ R) : Legal (1+P.length) (forest R) :=
  Legal.part (D:=forest J.cols.tail) (legal u h f step) ⟨[],by rw [List.append_nil];exact e.symm⟩

/-- 保护逆遍的同层递归。每次在新写出的余表中取下一列。此处记录根操作，
    高度中的递归另走一层，已读栈上的附件保持这里给定的值。 -/
inductive Traverse : Stack → Stack → Stack → Stack → Prop where
  | start {A R : Stack} : Traverse A R A R
  | pass {A R B T : Stack} {c : Column} : Traverse A R B (c::T) →
      (¬ Public (B ++ [c]) B.length ∨ menu B.length (PhysBT.body B.length T) = []) →
      Traverse A R (B ++ [c]) T
  | apply {A R B T : Stack} {c : Column} {W : Forest} {L : List Patch} : Traverse A R B (c::T) →
      Start B c (PhysBT.body B.length T) → Entrance B c (PhysBT.body B.length T) → (∀ s ∈ menu B.length (PhysBT.body B.length T), Table (B ++ [c]) (PhysBT.body B.length T) s) →
      execute B c (PhysBT.body B.length T) = some L → T = (PhysBT.body B.length T).cols ++ (shift (B.length+1) (PhysBT.body B.length T).cols.length W).cols →
      Traverse A R (B ++ [c]) ((finalBody B.length (PhysBT.body B.length T) L).cols ++ (shift (B.length+1) (finalBody B.length (PhysBT.body B.length T) L).cols.length W).cols)

theorem advance (g : Legal A.length (forest (b::R))) : Legal (A.length+1) (forest R) :=
  g.part (P:=[b]) (List.prefix_refl _)

theorem traverse_legal (g : Legal A.length (forest R)) (tr : Traverse A R B T) :
    Legal B.length (forest T) := by
  induction tr with
  | start => exact g
  | pass _ _ ih => rw [List.length_append,List.length_singleton];exact advance ih
  | apply _ st en tab run eq ih =>
    obtain ⟨Y,⟨y,_,_,join,K,⟨j,_,r⟩,_⟩,_⟩ := rejoin (advance ih) st en tab
    obtain rfl := Option.some.inj (run.symm.trans j)
    obtain rfl := shift_inj _ _ (cols_inj (List.append_cancel_left (eq.symm.trans y)))
    rw [List.length_append,List.length_singleton]
    exact (join _ _ r).1
end R5ZStableCrownBT
