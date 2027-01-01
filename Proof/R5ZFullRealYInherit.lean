import R5ZFullRealYRows
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5ZFullRealY
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY
open R5ZStableLineY (Key unit leaf base add difference)
open R5ZFullWriteY R5ZFullWriteY.Reduced
open OmegaY.Normalization.Scale Table
variable {i j k n : ℕ} {a : Key}

theorem costD : unit < D := (can_pay 0).trans (top_lt 0)
theorem costI : unit < I := R5ZStableLineY.unit_pos 0 0

theorem low_visit {g : Group} {s : Allocation} {h : Addr} (d : h.deg = 0)
    (l : s.last < h) (r : s.total < g.target) (t : add s.total [a] < g.target) :
    visit g s (some (h,[a])) = some {s with last := h, total := add s.total [a], axis.rows := s.axis.rows ++ [(h,[a])]} := by
  simp [visit,r.ne,d,l.not_ge,t.not_gt,save,guard,l]

theorem low_fold (h : i < j) (k : ℕ) (a : Key) :
    ((lows i k).map some).foldlM (visit (batch j a)) (stageAt j i) = some (pending j i k) := by
  obtain ⟨xs,_,e⟩ := after_pre h a
  induction k with
  | zero =>
    have t : add (stageAt j i).total [K i] < (batch j a).target := by
      rw [stageAt,batch];dsimp only
      rw [paid_add _ (can_pay _) (top_lt _).le,e];exact cheaper _ _ _
    have r : (stageAt j i).total < (batch j a).target := by
      rw [stageAt,batch];dsimp only;rw [e];exact paid_lt _ costD _
    rw [lows_zero,List.map_singleton,List.foldlM_cons,low_visit rfl (before i) r t]
    simp only [Option.bind_eq_bind,Option.bind_some,List.foldlM_nil,stageAt,
      paid_add _ (can_pay _) (top_lt _).le]
    rfl
  | succ k ih =>
    have t : add (pending j i k).total [K (i+k+1)] < (batch j a).target := by
      simp only [pending,batch,add_low _ (top_lt _).le (incK (Nat.lt_succ_self _)),e]
      exact cheaper _ _ _
    have r : (pending j i k).total < (batch j a).target := by
      simp only [pending,batch,e];exact cheaper _ _ _
    rw [lows_step,List.map_append,List.foldlM_append,ih,Option.bind_eq_bind,Option.bind_some,
      List.map_singleton,List.foldlM_cons,low_visit rfl (next_low i k) r t]
    simp only [Option.bind_eq_bind,Option.bind_some,List.foldlM_nil,pending,
      add_low _ (top_lt _).le (incK (Nat.lt_succ_self _)),lows_step,List.append_assoc]
    rfl

theorem extend_pay (h : i < j) (a : Key) (e : i+k+1 = j) :
    lowPay (batch j a) (pending j i k) (ext i j) (some 1) = some (pending j i (k+1),1) := by
  subst j
  obtain ⟨xs,_,v⟩ := after_pre h a
  have ne := (top_lt (i+k)).ne
  have d : difference (pre i [K (i+k)]) (pre i (D::xs)) = D::xs := by
    rw [diff_pre];simp [difference,K,ne]
  have l := next_low i k
  have u := (cheaper i (i+k+1) xs).not_gt
  simp only [lowPay,pending,batch,l,if_true,v,d,List.head?_cons,Option.bind_eq_bind,
    Option.bind_some,show exponent D = 1 from rfl,show pureFee D = true from rfl,
    Option.getD_some,Nat.add_zero,min_self,Nat.one_ne_zero,if_false,
    show 1-1 = 0 from rfl,add_low _ (top_lt _).le (incK (Nat.lt_succ_self _)),u]
  simp [save,guard,l,add_low _ (top_lt _).le (incK (Nat.lt_succ_self _)),lows_step,K]
  exact ⟨rfl,rfl⟩

theorem add_D (i j : ℕ) : add (pre i [K j]) [D] = pre (i+1) [] := by
  rw [add_low _ le_rfl (top_lt _),pre_step]

theorem post (h : i < j) (a : Key) (e : i+k+1 = j) :
    positive (batch j a) (ext i j) 1 (pending j i (k+1)) 0 = some (stageAt j (i+1)) := by
  obtain ⟨xs,ne,v⟩ := after_pre h a
  have p : pre (i+1) [] < pre i (D::xs) := by
    rw [pre_step];apply pre_lt;apply List.cons_lt_cons_iff.mpr;right
    exact ⟨rfl,by cases xs with | nil => contradiction | cons => exact List.Lex.nil⟩
  have u : ext i j < hi i := Addr.tip_lt _ _ _
  have t : highEvent 1 (ext i j) = hi i := by simp [highEvent,ext,hi,bare,Addr.deg]
  simp only [positive,batch,pending,lowAt,e,show i+(k+1) = j from e,v,(cheaper i j xs).ne,
    t,u.not_ge,show leaf 1 0 = D from rfl,add_D,p,true_or,or_self,if_false,if_true]
  simp [save,guard,u,add_D,stageAt,blocks_step,holds_step,prev,paid,show j-i = k+1 by omega,K]

theorem high_visit (h : i < j) (a : Key) (e : i+k+1 = j) :
    visit (batch j a) (pending j i k) (some (hi i,[D])) = some (stageAt j (i+1)) := by
  obtain ⟨xs,_,v⟩ := after_pre h a
  have ne : (pending j i k).total ≠ (batch j a).target := by
    simp only [pending,batch,v];exact (cheaper _ _ _).ne
  have t : lowEvent (batch j a).q (hi i) = ext i j := by
    simp [batch,hi,lowEvent,ext,bare,h]
  have u : highEvent 1 (ext i j) = hi i := by simp [highEvent,ext,hi,bare,Addr.deg]
  have w : lowAt i k < hi i := (next_low i k).trans (Addr.tip_lt _ _ _)
  have b : ¬ hi i ≤ (pending j i k).last := w.not_ge
  simp only [visit,ne,if_false,show (hi i).deg = 1 from rfl,Nat.one_ne_zero,
    Option.map_some,Option.getD_some,t,u,b,extend_pay h a e,Option.bind_eq_bind,Option.bind_some]
  rw [show List.range 1 = [0] from rfl,List.foldlM_cons,post h a e];rfl

theorem sweep (h : i ≤ j) (a : Key) :
    ((blocks j i).map some).foldlM (visit (batch j a)) {} = some (stageAt j i) := by
  induction i with
  | zero =>
    have l : ground ≤ secondRow := first_lt.le
    simp [blocks_zero,visit,l,show secondRow.deg = 0 from rfl,stageAt,prev,paid,holds_zero]
  | succ i ih =>
    rw [blocks_step,List.map_append,List.map_append,List.foldlM_append,List.foldlM_append,
      ih (by omega),Option.bind_eq_bind,Option.bind_some,low_fold h _ _,
      Option.bind_some,List.map_singleton,List.foldlM_cons,
      high_visit h _ (by omega)]
    rfl
end R5ZFullRealY
