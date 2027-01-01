import R5ZSelfPacketBT
import R5ZTipOrderBT

/-! 实价的宿主号固定在本列。祖先名次取当前活动栈的位置。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZFrontOrdinaryOrder
open BTBMS R5Z.Phys R5Z.PhysBT
open R5Z.HistStart.Bare (bar)
open R5ZStableInflate (BTree BPacket Charges)
open R5ZStableScanY (plain one)
open R5ZTipOrder (Same First ordinary trees forestLT packets fee charges)
open R5ZFullTowerPacket (unpack)

variable {path : List ℕ} {p q z i j : ℕ}

theorem positions (s : path.Pairwise (· < ·)) (a : p ∈ path) (b : q ∈ path) :
    Same (· < ·) (· < ·) p q (path.idxOf p) (path.idxOf q) := by
  have mono : ∀ x ∈ path, ∀ y ∈ path, path.idxOf x < path.idxOf y → x < y := by
    intro x hx y hy l
    have h := List.pairwise_iff_getElem.mp s _ _ (List.idxOf_lt_length_iff.mpr hx)
      (List.idxOf_lt_length_iff.mpr hy) l
    simpa only [List.getElem_idxOf] using h
  refine ⟨⟨fun h => ?_,mono _ a _ b⟩,(List.idxOf_inj a).symm⟩
  rcases lt_trichotomy (path.idxOf p) (path.idxOf q) with l|e|l
  · exact l
  · exact (h.ne ((List.idxOf_inj a).mp e)).elim
  exact (h.not_gt (mono _ b _ a l)).elim

def End (z : ℕ) (R : Stack) (v : Forest) :=
  v = Tree.empty ∧ R = [] ∨ v = one ∧ R = [bar z 1]

abbrev height (z n : ℕ) (R : Stack) := forest (List.replicate n (bar z 2) ++ R)
abbrev units (n : ℕ) := List.replicate n (plain (Tree.empty : Forest))

theorem unpacked {e : ℕ × Forest} {a : ℕ × BPacket} (h : unpack z path e = some a) :
    e.1 ∈ path ∧ ∃ n R v, End z R v ∧ e.2 = height z n R ∧
      a = (path.idxOf e.1,.mk (units n) v) := by
  obtain ⟨p,⟨L⟩⟩ := e
  let test := fun c : Column => decide (c = bar z 2)
  let n := (L.takeWhile test).length
  have eq : L = List.replicate n (bar z 2) ++ L.drop n := by
    have t : L.takeWhile test = List.replicate n (bar z 2) :=
      List.eq_replicate_iff.mpr ⟨rfl,fun x g => of_decide_eq_true
        (List.all_eq_true.mp (List.all_takeWhile (p:=test)) x g)⟩
    have q : L.take n = L.takeWhile test := by
      simpa only [n,List.take_left] using congrArg (List.take n)
        (List.takeWhile_append_dropWhile (l:=L) (p:=test)).symm
    rw [←t,←q,List.take_append_drop]
  by_cases m : p ∈ path
  · refine ⟨m,n,L.drop n,?_⟩
    simp only [unpack,guard,m,if_true,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def] at h
    by_cases g : L.drop n = []
    · erw [if_pos g] at h;cases h
      exact ⟨_,.inl ⟨rfl,g⟩,congrArg forest eq,rfl⟩
    erw [if_neg g] at h
    by_cases g : L.drop n = [bar z 1]
    · erw [if_pos g] at h;cases h
      exact ⟨_,.inr ⟨rfl,g⟩,congrArg forest eq,rfl⟩
    erw [if_neg g] at h;contradiction
  simp [unpack,guard,m] at h

variable {R T : Stack} {v w : Forest}

theorem height_lt (a : End z R v) (b : End z T w) :
    height z i R < height z j T ↔ First (· < ·) (· < ·) i j v w := by
  have small : (Tree.empty : Forest) < one := Forest.empty_lt (by simp [one,Tree.empty])
  have barlt : tokens (bar z 1) < tokens (bar z 2) := List.Lex.cons List.Lex.nil
  induction i generalizing j with
  | zero =>
    cases j with
    | zero =>
      rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [First,height,forest,board_lt,board,small,small.not_gt]
    | succ j =>
      apply iff_of_true _ (.inl (Nat.zero_lt_succ _))
      rw [height,height,forest,forest,board_lt,List.replicate_succ]
      rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact List.Lex.nil
      exact List.Lex.rel barlt
  | succ i ih =>
    cases j with
    | zero =>
      apply iff_of_false _ (by simp [First])
      rw [height,height,forest,forest,board_lt,List.replicate_succ]
      rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact List.not_lt_nil _
      exact LT.lt.not_gt (List.Lex.rel barlt)
    | succ j =>
      rw [height,height,forest,forest,board_lt,List.replicate_succ,List.replicate_succ]
      simp only [List.cons_append,board,List.map_cons,List.cons_lt_cons_iff,lt_self_iff_false,
        true_and,false_or,First,Nat.succ_lt_succ_iff,Nat.succ.injEq]
      exact (board_lt _ _).symm.trans (ih (j:=j))

theorem plain_ir : ¬ trees ordinary (plain Tree.empty) (plain Tree.empty) := by
  simp [plain,R5ZTipOrder.tree_eq,R5ZTipOrder.tip_eq,R5ZTipOrder.tie,
    R5ZTipOrder.packet_eq,First,forestLT]

theorem units_lt : forestLT ordinary (units i) (units j) ↔ i < j := by
  induction i generalizing j with
  | zero => cases j <;> simp [forestLT,units,List.replicate_succ]
  | succ i ih =>
    cases j with
    | zero => simp [forestLT,units]
    | succ j =>
      simp only [units,List.replicate_succ,forestLT,R5ZTipOrder.lex_cons,First,plain_ir,
        false_or,true_and,Nat.succ_lt_succ_iff]
      exact ih

theorem price (a : End z R v) (b : End z T w) : Same (· < ·) (packets ordinary)
    (height z i R) (height z j T) (.mk (units i) v) (.mk (units j) w) := by
  have eq : units i = units j ↔ i = j := ⟨fun h => by
    simpa [units] using congrArg List.length h,fun h => h ▸ rfl⟩
  constructor
  · dsimp only;rw [height_lt a b,R5ZTipOrder.packet_eq,First,First,units_lt,eq]
  rw [le_antisymm_iff,← not_lt,← not_lt,height_lt a b,height_lt b a,
    R5ZTipStruct.Packet.mk.injEq,eq]
  rcases lt_trichotomy i j with h|rfl|h
  · simp [First,h,h.ne]
  · simp [First,le_antisymm_iff,not_lt]
  simp [First,h,h.ne']

theorem fees {a b : Column} {r t : Charges} (s : path.Pairwise (· < ·))
    (h : a.mapM (unpack z path) = some r) (g : b.mapM (unpack z path) = some t) :
    Same (· < ·) (charges ordinary) (tokens a) (tokens b) r t := by
  have run : ∀ {c : Column} {u : Charges}, c.mapM (unpack z path) = some u →
      List.Forall₂ (fun x y => unpack z path (ofLex x) = some y) (tokens c) u := by
    intro c u m
    induction c generalizing u with
    | nil => cases m;exact .nil
    | cons x c ih =>
      simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at m
      obtain ⟨_,f,_,k,rfl⟩ := m
      exact .cons f (ih k)
  apply Same.list (s:=fee (packets ordinary)) (r:=(· < ·)) (run h) (run g)
  intro x y u v e f
  obtain ⟨hx,n,R,l,k,ex,rfl⟩ := unpacked e
  obtain ⟨hu,m,T,w,d,eu,rfl⟩ := unpacked f
  have keys := positions s hx hu
  have size := price (i:=n) (j:=m) k d
  rw [←ex,←eu] at size
  delta fee
  simp only [Same,Prod.Lex.lt_iff,← ofLex.injective.eq_iff (a:=x) (b:=u),
    Prod.ext_iff (x:=ofLex x) (y:=ofLex u),Prod.mk.injEq]
  exact keys.pair size
end R5ZFrontOrdinaryOrder
