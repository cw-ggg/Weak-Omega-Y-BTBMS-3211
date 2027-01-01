import R5ZFrontBTWindowThree

/-! 把次数检查放在末次保护的实际源列，空日志分支可直接用低遍输入的包价。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5ZFrontBTWindow
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT
open R5Z.History R5Z.HistRun R5Z.HistLocal R5ZStableProtectBT
open R5ZStableCrownBT (PacketDomain PacketRows Pad FeesAt)
open R5ZStableInflate (RootTop)
open R5ZFrontBTGate (Provisional Window)
open R5ZStableBT (decodeHead)
variable {D K V H : Forest} {A R T : Stack} {x n p u : ℕ} {a b Y : Column} {L : List Patch}
  {t : Patch} {path : List ℕ}

theorem moved_first (a : Column) (n : ℕ) :
    freshTest (2+n) (priceRow (2+n) (PhysBT.move 1 n a)) = true ↔
    freshTest 2 (priceRow 2 a) = true := by
  have h := moved_inner n (by decide : 1 ≤ 2) a
  unfold PhysBT.row at h
  rw [h]
  cases priceRow 2 a with
  | nil => rfl
  | cons e R =>
    obtain ⟨p,k⟩ := e
    have shift : shiftVal 1 n p + 1 = 2+n ↔ p+1 = 2 := by
      unfold shiftVal;split <;> omega
    have size : (kappa 1 n 1 k).cols.length = k.cols.length := by
      cases k;simp [kappa,Tree.map,treeMapCols_eq_map,Tree.cols]
    change decide (shiftVal 1 n p + 1 = 2+n → kappa 1 n 1 k < pureFee ((kappa 1 n 1 k).cols.length+1)) = true ↔ _
    rw [freshTest,decide_eq_true_eq,decide_eq_true_eq,shift,size,← moved_pure 1 n,
      (kappa_strictMono 1 n 1).lt_iff_lt,moved_pure]

def fromRow (t : Patch) : Bool :=
  let z := 2+t.kept.length
  let a := t.before.cols[t.kept.length+1]?.getD []
  freshTest z (priceRow z a)

theorem from_row (w : Write [] [] t) : fromRow t = true ↔ entry 1 t.read = true := by
  have ne : t.read.cols ≠ [] := by
    intro e
    have h : t.read = Tree.empty := cols_inj e
    have c := w.close
    rw [h] at c
    change Closes [[]] Tree.empty t.new at c
    exact w.present (by rw [Protect.close_same c .empty];rfl)
  obtain ⟨a,T,k⟩ := List.exists_cons_of_ne_nil ne
  have v := w.read.layout
  have j := w.read.high
  rw [PhysBT.shift_cols,k,List.map_cons] at j
  obtain ⟨U,m⟩ := (show top _ _ t.rest <+: t.rest from (read_high _ _ _ _).1)
  rw [←j,List.cons_append] at m
  rw [←m] at v
  rw [fromRow,entry,v,List.getElem?_append_right (Nat.le_succ _),show t.kept.length.succ-t.kept.length = 1 by omega,
    k,List.head?_cons,Option.getD_some]
  exact moved_first _ _

def sourceTest (D : Forest) (L : List Patch) : Bool :=
  match L.getLast? with
  | none => entry 0 D
  | some t => fromRow t

theorem source_iff (s : Provisional H) (tr : Trace [] [] D L)
    (p : Pre ReadGuard [[]] (finalBody 0 D L).cols K.cols)
    (top : RootTop (decodeHead H) (forest ([]::K.cols))) :
    Window H ↔ gate H ≠ none ∨ sourceTest D L = true := by
  rw [guard_iff s tr p top,readTest,sourceTest]
  cases m : L.getLast? with
  | none => rfl
  | some t => exact or_congr Iff.rfl (from_row (tr.each _ (List.mem_of_getLast? m)).1).symm

/-- 读包时的两枚补裸不掩盖首个真槽。 -/
theorem packet_first (pad : Pad u a p Y) (fees : FeesAt x path Y) :
    ∃ F U n, a = (u,F)::U ∧ F = height x n := by
  cases pad with
  | zero => exact ⟨_,_,_,rfl,(fees _ (.head _)).2⟩
  | one => exact ⟨_,_,0,rfl,rfl⟩
  | two => exact ⟨_,_,0,rfl,rfl⟩

theorem paid_test (x u n : ℕ) (T : Column) :
    freshTest x (priceRow x ((u,height x n)::T)) = true := by
  change decide (u+1 = x → relKey x (height x n) < pureFee ((relKey x (height x n)).cols.length+1)) = true
  rw [decide_eq_true_eq,relative]
  exact fun _ => shorten_pure (pure_mono (Nat.lt_succ_self _))

theorem packet_write (q : t.before.cols[t.kept.length+1]? = some a)
    (pad : Pad u a p Y) (fees : FeesAt (2+t.kept.length) path Y) : fromRow t = true := by
  obtain ⟨F,T,n,rfl,rfl⟩ := packet_first pad fees
  rw [fromRow,q];exact paid_test _ _ _ _

theorem low_pure (A : Stack) (x n : ℕ) :
    LowPre A (height x n).cols (height x n).cols := by
  induction n generalizing A with
  | zero => exact .nil
  | succ n ih =>
    rw [height,Tree.cols,List.replicate_succ]
    refine .cons (.inl ⟨?_,rfl⟩) rfl ?_ (ih _)
    · rintro ⟨v,g⟩
      exact (lt_irrefl [Tree.empty]) g.pos
    intro i p H K e r
    have h := List.mem_of_getElem? r
    simp [R5ZRaisedBT.twice] at h
    obtain rfl := (Prod.mk.inj (Option.some.inj (e.symm.trans r))).2
    rw [h.2];exact .nil

theorem low_first (low : LowPre A ((a::R) : Stack) T) (pad : Pad u a p Y)
    (fees : FeesAt (x+1) path Y) : entry x (forest T) = true := by
  obtain ⟨F,U,n,rfl,rfl⟩ := packet_first pad fees
  cases low with
  | @cons A R T U b c _ eq slots _ =>
    obtain ⟨H,e⟩ := match_slot eq (i:=0) (p:=u) (H:=height (x+1) n) rfl
    have v := slots 0 u H _ rfl e
    obtain rfl := cols_inj (low_pre_unique v (low_pure _ _ _))
    obtain ⟨w,rfl⟩ := List.head?_eq_some_iff.mp (show b.head? = some (u,height (x+1) n) by
      rw [List.head?_eq_getElem?];exact e)
    exact paid_test _ _ _ _

theorem packet_low (low : LowPre [] V.cols ([]::D.cols)) (packet : PacketDomain V) :
    entry 0 D = true := by
  obtain ⟨hd,ns,rows⟩ := packet
  obtain ⟨R,e⟩ := List.head?_eq_some_iff.mp hd
  rw [e,List.tail_cons] at rows
  rw [e] at low
  cases low with
  | cons act _ _ next =>
    rcases act with ⟨_,rfl⟩|⟨_,flag,_⟩
    · cases rows with
      | nil => cases D; cases next; rfl
      | node pad _ _ _ fees =>
        rw [← unpack D]
        exact low_first next pad fees
    have q := flag.2;contradiction

/-- 无实写时首槽来自实付输入，有实写时只读末次匹配冠后的第一列。 -/
theorem packet_window (s : Provisional H) (tr : Trace [] [] D L)
    (pre : Pre ReadGuard [[]] (finalBody 0 D L).cols K.cols)
    (top : RootTop (decodeHead H) (forest ([]::K.cols)))
    (low : LowPre [] V.cols ([]::D.cols)) (packet : PacketDomain V)
    (last : ∀ t, L.getLast? = some t → ∃ a u p Y path,
      t.before.cols[t.kept.length+1]? = some a ∧ Pad u a p Y ∧ FeesAt (2+t.kept.length) path Y) :
    Window H := by
  apply (source_iff s tr pre top).mpr
  right;unfold sourceTest
  cases h : L.getLast? with
  | none => exact packet_low low packet
  | some t =>
    obtain ⟨_,_,_,_,_,e,pad,fees⟩ := last t h
    exact packet_write e pad fees
end R5ZFrontBTWindow
