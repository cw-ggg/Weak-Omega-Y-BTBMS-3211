import R5SeriesReadY

/-! 普通森林按其实际列长读高位层号与下标。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series.Program
open R5PointAnchor (code child duo bare blocks)
open R5Series.Ord (Jk Mk slot)
open TBMS.Native R4Validity

def readHeader : TBMS.Native.Column → ℕ
  | .snoc _ _ e => e.columns.length - 2
  | _ => 0

def two (c : TBMS.Native.Column) : Bool := c.entries.length == 2

def readCols (cs : List TBMS.Native.Column) : Key :=
  let K := readHeader (cs[1]?.getD .nil)
  let tail := cs.drop 2
  let m := (tail.takeWhile two).length
  let L := tail.length
  if L = 0 then .seed K
  else if m = L then .row K (m-1)
  else if m = 1 ∧ L = 2 then .five K
  else if (L-m)/(m+2) = 1 then .first K m
  else .inner K m ((L-m)/(m+2)-2)

def readB (x : BTBMS.Forest) : Key := readCols (enc x).columns

theorem ok_slot (K : ℕ) : readHeader (slot (K+1)) = K := by
  simp [readHeader,slot,Ord.H,Expr.columns]

theorem len_blocks (cs : List TBMS.Native.Column) (q : TBMS.Native.Column) (w i n : ℕ) :
    (blocks cs q w i n).length = n * (cs.length+1) := by
  induction n generalizing i with
  | zero => simp [blocks]
  | succ n ih => simp [blocks,ih,Nat.succ_mul];omega

theorem parent_cols (K m : ℕ) : ∃ x, code (orow (K+1) m) = (code x).snoc duo ∧
    (code x).columns = [.nil,slot (K+1)] ++ List.replicate m duo := by
  cases m with
  | zero => exact ⟨R5TriProbe.node (K+1),by rw [orow,Ord.M_zero,Ord.codeJ],by rw [Ord.node_eq];rfl⟩
  | succ m =>
    refine ⟨_,Ord.M_succ (K+1) m,?_⟩
    rw [Ord.M_children,Ord.codeJ,Ord.node_eq,List.replicate_succ];rfl

theorem tail_cols (K m n : ℕ) : ∃ t, (code (child (orow (K+1) m) (n+1))).columns =
    [.nil,slot (K+1)] ++ (List.replicate m duo ++ bare 1 :: t) ∧ (bare 1 :: t).length = (n+1)*(m+2) := by
  obtain ⟨x,u,z⟩ := parent_cols K m
  have l : (code x).columns = .nil :: slot (K+1) :: List.replicate m duo := z
  rw [R5PointAnchor.double_cols u l,z,List.append_assoc]
  have h := len_blocks (slot (K+1) :: List.replicate m duo) (bare 1)
    ([TBMS.Native.Column.nil,slot (K+1)] ++ List.replicate m duo).length 0 (n+1)
  rw [blocks,Nat.zero_mul,TBMSY.BTBMS.NER.Raw.fixedCol] at h ⊢
  refine ⟨_,rfl,?_⟩
  rw [h,List.length_cons,List.length_replicate]

theorem sub_read (K m n : ℕ) : readCols (code (child (orow (K+1) m) (n+1))).columns =
    if n+1=1 then .first K m else .inner K m (n-1) := by
  obtain ⟨t,r,l⟩ := tail_cols K m n
  let cs := [TBMS.Native.Column.nil,slot (K+1)] ++ (List.replicate m duo ++ bare 1 :: t)
  have h : readHeader (cs[1]?.getD .nil) = K := ok_slot _
  have g : ((cs.drop 2).takeWhile two).length = m := span (by decide) (by decide) _ _
  have w : (cs.drop 2).length = m+(n+1)*(m+2) := by
    change (List.replicate m duo ++ bare 1 :: t).length = _
    rw [List.length_append,List.length_replicate,l]
  rw [r]
  change readCols cs = _
  have b : m+2 ≤ (n+1)*(m+2) := Nat.le_mul_of_pos_left _ (by omega)
  simp only [readCols,h,g,w,if_neg (by omega : m+(n+1)*(m+2) ≠ 0),
    if_neg (by omega : m ≠ m+(n+1)*(m+2)),if_neg (by omega : ¬(m=1 ∧ m+(n+1)*(m+2)=2)),
    Nat.add_sub_cancel_left,Nat.mul_div_cancel _ (by omega : 0 < m+2),Nat.succ_sub_succ_eq_sub]

theorem readB_val (a : Key) : readB (ordinary a) = a := by
  rw [readB,← ordinary_val]
  change readCols (code (B a)).columns = _
  cases a with
  | seed K => rw [B,Ord.node_eq];exact congrArg Key.seed (ok_slot K)
  | five K => rw [B,Ord.codeM,Ord.codeJ,Ord.node_eq];exact congrArg Key.five (ok_slot K)
  | first K m => rw [B,sub_read K m 0,if_pos rfl]
  | row K m =>
    rw [B,orow,Ord.M_children,Ord.codeJ,Ord.node_eq]
    let cs := [TBMS.Native.Column.nil,slot (K+1),duo] ++ List.replicate m duo
    have h : readHeader (cs[1]?.getD .nil) = K := ok_slot _
    have g : ((cs.drop 2).takeWhile two).length = m+1 := by
      rw [show cs.drop 2 = List.replicate (m+1) duo by rw [List.replicate_succ];rfl]
      exact full (by decide) _
    have l : (cs.drop 2).length = m+1 := by simp [cs]
    change readCols cs = _
    simp [readCols,l,g,h]
  | inner K m n => rw [B,sub_read K m (n+1)];simp
end R5Series.Program
