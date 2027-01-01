import R5ZFullTowerBTPrice
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZFullTowerBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5ZStableBT R5ZStableCrownBT
open R5ZFullPairRank (pair row endSlot target headB)
open R5ZFullBTPair (D I pure_key last_key d_pos d_deg is_pure smaller)
variable {q m n k i : ℕ} {A B T : Stack} {b c : Column} {s : List Key}

theorem end_split (h : q ≤ k) : billEnd k = ds q ++ D 0 :: (ds (k-q) ++ [I true]) := by
  rw [billEnd,ds,show k+1 = q+(k-q+1) by omega,List.replicate_add,List.append_assoc]
  rfl

theorem same_part (q : ℕ) (s : List Key) :
    (((ds q).zip (ds q ++ s)).takeWhile fun v => decide (v.1 = v.2)).length = q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change (((D 0 :: ds q).zip (D 0 :: (ds q ++ s))).takeWhile fun v => decide (v.1 = v.2)).length = _
    simp only [List.zip_cons_cons,List.takeWhile_cons,decide_true,↓reduceIte,List.length_cons,ih]

theorem first_diff (q : ℕ) (a : Key) (s : List Key) : (ds q ++ a::s)[q]? = some a := by
  simp [ds]

theorem gate (p : PhysBT.parent (priceRow (q+1) c) 0 = some q)
    (h : charge q (priceRow (q+1) c) = ds q ++ D 0 :: s) (T : Stack) :
    pureTop q (base q) (forest (c::T)) = some (ds (q+1)) := by
  have lt : ds q < ds q ++ D 0 :: s := by
    simpa using (List.Lex.append_left (· < ·) (show ([] : List Key) < D 0 :: s from List.Lex.nil) (ds q))
  have p0 : (ds q ++ D 0 :: s).head? = some (D 0) := by cases q <;> rfl
  have add : nu (ds q ++ [D 0]) = ds (q+1) := by
    rw [show ds q ++ [D 0] = ds (q+1) from List.replicate_succ'.symm,nu_of_noninc (ds_sort _)]
  by_cases z : q = 0
  · subst q
    have b : two < ds 0 ++ D 0 :: s := List.Lex.rel (d_pos 0)
    have f : ((two.zip (ds 0 ++ D 0 :: s)).takeWhile fun v => decide (v.1 = v.2)).length = 0 := by
      simp [two,ds,List.zip,(d_pos 0).ne]
    have a : nu (two ++ [D 0]) = ds 1 := rfl
    simp only [pureTop,base_mark,Tree.cols,List.head?_cons,Option.bind_some,p,h,guard,Option.bind_eq_bind,
      Option.pure_def,show (base 0).isEmpty = true from rfl,ite_true,b,f,first_diff,p0,is_pure,
      decide_true,Bool.and_true,a]
  have ne : (base q).isEmpty = false := by simp [base,z]
  simp only [pureTop,base_mark,Tree.cols,List.head?_cons,Option.bind_some,p,h,guard,Option.bind_eq_bind,
    Option.pure_def,ne,Bool.false_eq_true,↓reduceIte,base_amount,lt,same_part,first_diff,p0,is_pure,
    decide_true,Bool.and_true,add]

theorem again (q : ℕ) (T : Stack) : pureTop q (base q) (forest (cap q :: T)) = some (ds (q+1)) := by
  apply gate (s:=[]) (cap_parent q)
  rw [cap_charge];exact List.replicate_succ'

theorem insert_gate (h : q ≤ k) :
    pureTop q (base q) (forest [row q k true]) = some (ds (q+1)) :=
  gate (end_parent _ _) ((end_charge _ _).trans (end_split h)) _

theorem last_gate (k : ℕ) : pureTop (k+1) (base (k+1)) (forest [row (k+1) k true]) = none := by
  have f : positivePure (I true) = false := by decide +kernel
  have ne : (base (k+1)).isEmpty = false := rfl
  simp only [pureTop,base_mark,Tree.cols,List.head?_cons,Option.bind_some,end_parent,end_charge,
    guard,Option.bind_eq_bind,Option.pure_def,ne,Bool.false_eq_true,↓reduceIte,base_amount,end_lt]
  simp [billEnd,same_part,first_diff,f]

theorem rest_nil (n : Noninc s) (h : ds q ≤ s) : rest (priceRow q (base q)) s = [] := by
  rw [rest];apply List.drop_eq_nil_of_le
  rw [BT.pos];apply le_trans _ (cursor_mono _ (nu_noninc _) n (show amount (priceRow q (base q)) ≤ s by
    rw [base_amount];exact h))
  have a := pos_amount (priceRow q (base q)) []
  rw [List.append_nil] at a;exact a.ge

theorem cap_head (q : ℕ) : headColumn q (q+1) (base q) (ds (q+1)) = cap q := by
  apply (price_eq (q+1) _ _).mp
  rw [head_relative (Nat.le_succ q) _ (ds_early _ _),cap_key,reply,
    rest_nil (ds_sort _) (ds_lt (Nat.lt_succ_self q)).le,List.append_nil]

theorem end_head (k : ℕ) : headColumn (k+1) (k+2) (base (k+1)) (billEnd k) = row (k+1) k true := by
  apply (price_eq (k+2) _ _).mp
  rw [head_relative (Nat.le_succ _) _ (end_early _ _),end_key,reply,
    rest_nil (end_sort _) (end_lt k).le,List.append_nil]
end R5ZFullTowerBT
