import R5ZStableProtectBTSurface
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}

/-- 真首差在右串用完之前。 -/
theorem common_lt (lt : Q < s) :
    ((Q.zip s).takeWhile fun u => decide (u.1 = u.2)).length < s.length := by
  induction s generalizing Q with
  | nil => exact (List.not_lt_nil _ lt).elim
  | cons h s ih =>
    cases Q with
    | nil => simp
    | cons k Q =>
      rw [List.zip_cons_cons,List.takeWhile_cons]
      split
      · rename_i e
        obtain rfl : k = h := of_decide_eq_true e
        exact Nat.succ_lt_succ (ih ((List.cons_lt_cons_iff.mp lt).resolve_left (lt_irrefl _)).2)
      simp

/-- 实际最高纯口的首件，同时也是其重复价的末件。 -/
theorem pure_data (h : pureTop x b D = some s) :
    let k := if b.isEmpty then two else amount (priceRow x b)
    mark (priceRow x b) = none ∧ k < s ∧ ∃ a n c,
      s = List.replicate (n+1) a ∧ positivePure a = true ∧ s = nu (k ++ [a]) ∧
      D.cols.head? = some c ∧ (charge x (priceRow (x+1) c)).head? = some a := by
  obtain ⟨a,n,p,r⟩ := purePower h
  simp only [pureTop,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
  obtain ⟨_,m,c,u,_,_,_,_,v,_,_,test,eq⟩ := h
  have none : mark (priceRow x b) = none := by split at m <;> first | assumption | contradiction
  split at test
  · rename_i yes
    simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
    let k := if b.isEmpty then two else amount (priceRow x b)
    have e : s = nu (k ++ [v]) := (Option.some.inj eq).symm
    have w := p.symm.trans e
    rw [List.replicate_succ',nu_append_singleton,nuStep] at w
    obtain rfl := (List.append_singleton_inj.mp w).2
    refine ⟨none,?_,_,n,c,p,r,e,u,yes.2⟩
    have so : Noninc k := by unfold k;split;· simp [two,Noninc]
                             exact nu_noninc _
    change k < s
    rw [e]
    have gt := cutQuery_lt_succ (k ++ [a]) (k:=k.length) (by simp)
    rwa [cutQuery,List.take_left,nu_of_noninc so,cutQuery,List.take_of_length_le (by simp)] at gt
  contradiction

theorem pure_crown (h : pureTop x b D = some s) (rest0 : rest (priceRow x b) s = [])
    (k : KeyOK x s) (e : E.cols = History.crown x b s [] :: T) : pureTop x b E = some s := by
  obtain ⟨m,l,a,n,_,p,v,h0,_⟩ := pure_data h
  let Q := if b.isEmpty then two else amount (priceRow x b)
  let j := ((Q.zip s).takeWhile fun u => decide (u.1 = u.2)).length
  have u : s[j]? = some a := by
    have f : j < s.length := common_lt l
    rw [p,List.length_replicate] at f
    rw [p,List.getElem?_replicate,if_pos f]
  have hd : s.head? = some a := by rw [p,List.replicate_succ];rfl
  have paid := (first_parent (x+1)).mpr (first_crown k.2.2 k.2.1 b [])
  have cost : charge x (priceRow (x+1) (History.crown x b s [])) = s := by
    rw [History.crown,List.length_nil,Nat.add_zero,head_relative (by omega) _ k.2.2,reply,rest0,List.append_nil,charge]
    have t := List.takeWhile_append_of_pos (l₂:=[]) (p:=fun y : ℕ × Key => y.1 == x)
      (l₁:=bill x s) (by intro y h;obtain ⟨_,_,rfl⟩ := List.mem_map.mp h;exact beq_self_eq_true _)
    simp only [List.append_nil,List.takeWhile_nil] at t
    rw [t,amount,keys_bill,nu_of_noninc k.1]
  change Q < s at l
  change s = nu (Q ++ [a]) at h0
  simp only [pureTop,m,guard,e,List.head?_cons,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    paid,cost,↓reduceIte]
  unfold j Q at u
  unfold Q at l h0
  simp only [l,u,hd,v,↓reduceIte,decide_true,Bool.and_self,Option.bind_some,← h0]

/-- 真增长后，不可能因重算首次纯口而跳过本门。 -/
theorem no_pure_write (w : Write A b t) (fit : Fit (A.length+1) t.new)
    (z : rest (priceRow A.length b) t.fee = []) : pureTop A.length b t.new ≠ some t.fee := by
  intro h
  obtain ⟨_,_,a,n,c,p,_,_,head,hfirst⟩ := pure_data h
  have small : HistEntry.Small A.length t.fee t.new.cols := by
    intro d hd _ u v r y
    obtain rfl := Option.some.inj (head.symm.trans hd)
    rw [p,List.replicate_succ] at r
    obtain rfl := Option.some.inj r
    obtain ⟨T,e⟩ := List.head?_eq_some_iff.mp hd
    rw [← unpack t.new,e] at fit
    change (nu (firstBill A.length c)).head? = _ at hfirst
    rw [nu_of_noninc (first_sorted (fit_cons.mp fit).1.ord)] at hfirst
    exact (Option.some.inj (y.symm.trans hfirst)).le
  obtain ⟨g,x,m,r⟩ := w.cover
  have u := pureStop (j:=g) (R:=t.new.cols) h (by rw [x,unpack];exact fit) (by rw [x];exact small) m
  rw [unpack] at u
  rw [Protect.Protected,u] at r
  have e : t.kept = [] := Tree.node.inj (Protect.close_same r .empty)
  apply w.read.openGate.2 z
  apply pure_crown h z ⟨w.key.2.1,w.key.2.2,w.key.1⟩ (T:=t.rest)
  rw [w.read.layout,e,List.nil_append]
end R5ZStableProtectBT
