import R5ZFrontOrdinaryOrderTransfer
/-! 两件实价分别携带任意次数。第三列只给新根一裸，实付仍送还旧根。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace R5ZFrontOrdinaryOrder.Family
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.PhysBT R5Z.HistStart.Bare
open R5ZFullBTPair (pureH firstRow)
open R5ZFullTowerPacket (StackRun unpack)
open R5ZStableScanY (one)
open R5ZStableInflate (BTree BPacket)
open R5ZSelfPacketBT (ReadBT Reads seed)
open R5ZTipOrder (Same forestLT ordinary)
open R5ZStableBT (encodeHead)

abbrev extra (z m : ℕ) := height z m [bar z 1]
abbrev paidAt (p z k m : ℕ) : Column := [(p,pureH z k),(p,extra z m)]
abbrev last (p k m : ℕ) := paidAt p (p+1) k m ++ [(p,Tree.empty)]
abbrev base (k m : ℕ) := original k [(0,extra 1 m),(0,Tree.empty)]
abbrev table (k m : ℕ) := forest [[],firstRow k,paidAt 1 2 k m,
  (2,Tree.empty)::paidAt 1 3 k m,last 3 k m]

abbrev delta (k : ℕ) : BPacket := .mk (units (k+1)) Tree.empty
abbrev unit (m : ℕ) : BPacket := .mk (units m) one
abbrev nilFee : BPacket := .mk [] Tree.empty
abbrev feesAt (j k m : ℕ) := [(j,delta k),(j,unit m)]
abbrev leaf (k m : ℕ) : BTree := .mk (.odd 2 (feesAt 2 k m ++ [(2,nilFee)]) []) nilFee
abbrev next (k m : ℕ) : BTree := .mk (.odd 1 (feesAt 1 k m) [leaf k m]) nilFee
abbrev low (k m : ℕ) : BTree := .mk (.odd 1 (feesAt 1 k m) []) (.mk [next k m] Tree.empty)
abbrev trees (k m : ℕ) : List BTree := [.mk (.odd 0 [(0,delta k)] [low k m]) nilFee]

variable {m k p z j : ℕ} {path : List ℕ}

theorem smaller (h : m ≤ k) : extra z m < pureH z k := by
  have a : End z [bar z 1] one := .inr ⟨rfl,rfl⟩
  have b : End z [] Tree.empty := .inl ⟨rfl,rfl⟩
  simpa only [height,List.append_nil] using (height_lt (i:=m) (j:=k+1) a b).mpr
    (.inl (Nat.lt_succ_of_le h))

theorem pop {A B : Column} (u : R5ZStableCrownBT.Prune p (pureH z k) A B) :
    R5ZStableCrownBT.Prune p (pureH z k) (A ++ [(p,Tree.empty)]) B :=
  .pop ⟨rfl,Forest.empty_lt (R5ZFullBTPair.pos _ _)⟩ u

theorem leading : StackRun (seed p p) [(p,pureH z k)] [(p,pureH z k)] :=
  .cons (pop (pop (A:=[]) (.stop (by simp)))) .nil

theorem remain (h : m ≤ k) (a : Column) : StackRun (a ++ [(p,pureH z k)]) [(p,extra z m)]
    (a ++ [(p,pureH z k)] ++ [(p,extra z m)]) := by
  apply StackRun.cons _ StackRun.nil
  refine .stop ?_
  intro e t
  rw [List.getLast?_concat] at t;cases t
  exact fun g => (smaller h).not_gt g.2

theorem pair (h : m ≤ k) : StackRun (seed p p) (paidAt p z k m) (paidAt p z k m) :=
  R5ZFullTowerPacket.stack_append leading (remain h [])

theorem send_back (h : m ≤ k) : StackRun (seed 2 1) (paidAt 1 3 k m)
    ((2,Tree.empty)::paidAt 1 3 k m) := by
  refine .cons (pop (A:=[(2,Tree.empty)]) (.stop ?_)) (remain h [(2,Tree.empty)])
  intro e t;cases t;exact fun g => (by decide : 2 ≠ 1) g.1

theorem final_pay (h : m ≤ k) : StackRun (seed 3 3) (last 3 k m) (last 3 k m) := by
  refine R5ZFullTowerPacket.stack_append (pair h) (.cons (.stop ?_) .nil)
  intro e _ g;exact (empty_le_D3 _).not_gt g.2

theorem scan (n z : ℕ) (R : Stack) (g : R = [] ∨ R = [bar z 1]) :
    ((List.replicate n (bar z 2) ++ R).takeWhile fun c => decide (c = bar z 2)).length = n := by
  induction n with
  | zero => rcases g with rfl|rfl <;> simp [bar,List.replicate_succ]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,List.takeWhile_cons,if_pos (decide_eq_true rfl),
      List.length_cons,ih]

theorem read_delta (a : p ∈ path) (e : path.idxOf p = j) :
    unpack z path (p,pureH z k) = some (j,delta k) := by
  have eq := scan (k+1) z [] (.inl rfl)
  rw [List.append_nil] at eq
  simp only [unpack,guard,a,if_true,Option.bind_eq_bind,Option.bind_some,Tree.cols,eq,
    List.drop_replicate,Nat.sub_self,List.replicate_zero,e];rfl

theorem read_unit (a : p ∈ path) (e : path.idxOf p = j) :
    unpack z path (p,extra z m) = some (j,unit m) := by
  have eq := scan m z [bar z 1] (.inr rfl)
  have dr : (List.replicate m (bar z 2) ++ [bar z 1]).drop m = [bar z 1] := by
    simpa only [List.length_replicate] using List.drop_left (l₁:=List.replicate m (bar z 2)) (l₂:=[bar z 1])
  simp only [unpack,guard,a,if_true,Option.bind_eq_bind,Option.bind_some,Tree.cols,eq,dr,e];rfl

theorem read_pair (a : p ∈ path) (e : path.idxOf p = j) :
    (paidAt p z k m).mapM (unpack z path) = some (feesAt j k m) := by
  rw [paidAt,List.mapM_cons,read_delta a e,List.mapM_cons,read_unit a e];rfl

theorem read_last (h : m ≤ k) : Reads 4 3 [0,1,3] [last 3 k m] [leaf k m] := by
  refine .node (j:=2) (ks:=[]) (r:=feesAt 2 k m ++ [(2,nilFee)])
    (p:=3) (B:=[]) (S:=[]) (y:=last 3 k m) (.zero (R5ZFullBTPair.pos _ _))
    (by decide) rfl (final_pay h) ?_ rfl rfl .nil rfl .nil
  change (paidAt 3 4 k m ++ [_]).mapM (unpack 4 [0,1,3]) = _
  rw [List.mapM_append,read_pair (j:=2) (by decide) rfl];rfl

theorem read_next (h : m ≤ k) :
    Reads 3 2 [0,1,2] [(2,Tree.empty)::paidAt 1 3 k m,last 3 k m] [next k m] := by
  exact .node (j:=1) (ks:=[leaf k m]) (r:=feesAt 1 k m) (p:=1) (B:=[last 3 k m]) (S:=[])
    (y:=paidAt 1 3 k m) (.one (R5ZFullBTPair.pos _ _)) (by decide) rfl (send_back h)
    (read_pair (by decide) rfl) rfl rfl (read_last h) rfl .nil

theorem read_low (h : m ≤ k) : Reads 2 1 [0,1]
    [paidAt 1 2 k m,(2,Tree.empty)::paidAt 1 3 k m,last 3 k m] [low k m] := by
  exact .node (j:=1) (ks:=[next k m]) (r:=feesAt 1 k m) (p:=1)
    (B:=[(2,Tree.empty)::paidAt 1 3 k m,last 3 k m]) (S:=[]) (y:=paidAt 1 2 k m)
    (.zero (R5ZFullBTPair.pos _ _)) (by decide) rfl (pair h)
    (read_pair (by decide) rfl) rfl rfl (read_next h) rfl .nil

theorem read_table (h : m ≤ k) : ReadBT (table k m) (trees k m) := by
  refine ⟨_,rfl,?_,fun t g => by rw [List.mem_singleton.mp g];rfl⟩
  refine .node (j:=0) (ks:=[low k m]) (r:=[(0,delta k)]) (p:=0)
    (B:=[paidAt 1 2 k m,(2,Tree.empty)::paidAt 1 3 k m,last 3 k m]) (S:=[]) (y:=firstRow k)
    (.zero (R5ZFullBTPair.pos _ _)) (by decide) rfl leading ?_ rfl rfl (read_low h) rfl .nil
  rw [firstRow,List.mapM_cons,read_delta (j:=0) (by decide) rfl];rfl

theorem write_table (h : m ≤ k) : R5ZSelfPacketBT.writeBT 4 (trees k m) = some (table k m) :=
  R5ZSelfPacketBT.writeBT_spec.mpr ⟨(read_table h).write,le_rfl⟩

theorem move_extra {x : ℕ} (l : x ≤ z) : shift x 1 (extra z m) = extra (z+1) m := by
  simp only [shift,Tree.map,treeMapCols_eq_map,List.map_append,List.map_replicate,
    bar,treeMapCol_eq_map,List.map_cons,List.map_nil,shiftVal,if_pos l]
  rfl

theorem move_pure {x : ℕ} (l : x ≤ z) : shift x 1 (pureH z k) = pureH (z+1) k := by
  simp only [shift,Tree.map,treeMapCols_eq_map,List.map_replicate,
    bar,treeMapCol_eq_map,shiftVal,if_pos l]
  rfl

theorem moved (p : ℕ) : copy p (last p k m) = last (p+1) k m := by
  change (shiftVal p 1 p,shift p 1 (pureH (p+1) k)) ::
    [(shiftVal p 1 p,shift p 1 (extra (p+1) m)),(shiftVal p 1 p,Tree.empty)] = _
  rw [move_pure (Nat.le_succ p),move_extra (Nat.le_succ p),shiftVal,if_pos le_rfl];rfl

theorem turned : R5Z.BT.lowColumn 2 (paidAt 1 2 k m) = (2,Tree.empty)::paidAt 1 3 k m := by
  rw [R5Z.BT.low_shift]
  change (2,Tree.empty)::[(1,shift 2 1 (pureH 2 k)),(1,shift 2 1 (extra 2 m))] = _
  rw [move_pure le_rfl,move_extra le_rfl]

theorem source (h : m ≤ k) : Source (transfer 2) (encodeHead (base k m)) (trees k m) := by
  refine ⟨[last 0 k m],_,rfl,?_,read_table h⟩
  have g : Rows (transfer 2) [last 0 k m]
      [firstRow k,(copy 0 (last 0 k m)).take 2,
       R5Z.BT.lowColumn 2 ((copy 0 (last 0 k m)).take 2),copy 2 (copy 1 (copy 0 (last 0 k m)))] :=
    .thenDo .cap (.inside (.thenDo .lift (.thenDo .cap (.thenDo (.inside .lift) .turn))))
  rw [moved,moved,moved,show (last 1 k m).take 2 = paidAt 1 2 k m from rfl,turned] at g
  exact g

theorem same {i j : ℕ} (a : m ≤ k) (b : j ≤ i) :
    Same (· < ·) (forestLT ordinary) (encodeHead (base k m)) (encodeHead (base i j))
      (trees k m) (trees i j) := dst (source a) (source b)

end R5ZFrontOrdinaryOrder.Family

/-! 任意多同胞，各自拥有独立的次数和宿主序号。 -/
namespace R5ZFrontOrdinaryOrder.Many
open BTBMS R5Z.PhysBT R5ZFrontOrdinaryOrder.Family
open R5ZFullBTPair (pureH)
open R5ZStableInflate (BTree)
open R5ZStableBT (encodeHead)
open R5ZSelfPacketBT (Reads ReadBT writeBT)
open R5ZTipOrder (Same forestLT ordinary)

def columns (z : ℕ) (l : List ℕ) : Stack :=
  (l.zipIdx z).map fun u => [(0,pureH u.2 u.1)]

theorem next_column (z k : ℕ) (l : List ℕ) :
    columns z (k::l) = [(0,pureH z k)] :: columns (z+1) l := rfl

abbrev item (k : ℕ) : BTree := .mk (.odd 0 [(0,delta k)] []) nilFee
abbrev tableOf (l : List ℕ) := forest ([]::columns 1 l)
abbrev headOf (l : List ℕ) := encodeHead (tableOf l)

variable {l m : List ℕ} {z : ℕ}

theorem read_rows (pos : 0 < z) : Reads z 0 [0] (columns z l) (l.map item) := by
  induction l generalizing z with
  | nil => exact .nil
  | cons k l ih =>
    refine .node (j:=0) (ks:=[]) (r:=[(0,delta k)]) (p:=0) (B:=[]) (S:=columns (z+1) l)
      (y:=[(0,pureH z k)]) (.zero (R5ZFullBTPair.pos _ _)) (by decide) rfl leading ?_ ?_ rfl
      .nil rfl (ih (Nat.zero_lt_succ z))
    · rw [List.mapM_cons,read_delta (j:=0) (by decide) rfl];rfl
    cases l with
    | nil => rfl
    | cons =>
      delta body
      simp only [List.zipIdx_cons,List.map_cons,Tree.cols,List.takeWhile_cons,below]
      erw [if_neg (fun h => pos.not_ge (of_decide_eq_true h))]

theorem read_tableOf (l : List ℕ) : ReadBT (tableOf l) (l.map item) := by
  refine ⟨_,rfl,read_rows (by decide),?_⟩
  intro a h;obtain ⟨_,_,rfl⟩ := List.mem_map.mp h;rfl

theorem write_tableOf (l : List ℕ) : writeBT l.length (l.map item) = some (tableOf l) := by
  refine R5ZSelfPacketBT.writeBT_spec.mpr ⟨(read_tableOf l).write,?_⟩
  change (columns 1 l).length ≤ l.length
  simp [columns]

theorem source (l : List ℕ) : Source .keep (headOf l) (l.map item) :=
  ⟨_,_,rfl,.keep,read_tableOf l⟩

theorem same (l m : List ℕ) : Same (· < ·) (forestLT ordinary) (headOf l) (headOf m)
    (l.map item) (m.map item) :=
  dst (candidate ⟨_,read_tableOf l⟩ (write_tableOf l) rfl .keep) (source m)

theorem lex (z : ℕ) : forest (columns z l) < forest (columns z m) ↔ l < m := by
  induction l generalizing m z with
  | nil => cases m <;> simp [columns,forest,R5Z.Phys.board_lt,R5Z.Phys.board]
  | cons k l ih =>
    cases m with
    | nil => simp [columns,forest,R5Z.Phys.board_lt,R5Z.Phys.board]
    | cons i m =>
      have e : End z [] Tree.empty := .inl ⟨rfl,rfl⟩
      have h : pureH z k < pureH z i ↔ k < i := by
        simpa [height,R5ZTipOrder.First] using (height_lt (i:=k+1) (j:=i+1) e e)
      have a : pureH z k = pureH z i ↔ k = i := by
        refine ⟨fun g => ?_,by rintro rfl;rfl⟩
        simpa [Tree.cols] using congrArg (fun F : Forest => F.cols.length) g
      rw [next_column,next_column,cons_lt,ih]
      simp [List.cons_lt_cons_iff,Prod.Lex.lt_iff,h,a]

theorem parameters (l m : List ℕ) : Same (· < ·) (forestLT ordinary) l m (l.map item) (m.map item) := by
  have h := Same.linear (enc_lt.trans (lex (l:=l) (m:=m) 1)) (enc_lt.trans (lex 1))
  exact ⟨h.1.symm.trans (same l m).1,h.2.symm.trans (same l m).2⟩
end R5ZFrontOrdinaryOrder.Many
