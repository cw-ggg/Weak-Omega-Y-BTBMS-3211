import R5ZEvenBodyPhysical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
namespace R5ZEvenBody
open BTBMS R5Z.PhysBT R5Z.HistStart.Bare R5ZTipCompress
open R5ZZoneBTRun (Body SignedCol zones values values_eq read read_cons Forward key)
open R5ZStableScanY (bCodec two)
open R5Z.Cantor.Codec (forests)

/-- 无洞时，q 占 0，z 占 1，随后逐列增一。 -/
def index (q z p : ℕ) : ℕ := if p = q then 0 else p-z+1

def parent (q z i : ℕ) : ℕ := if i = 0 then q else z + (i-1)

theorem parent_index (q z p : ℕ) (h : p = q ∨ z ≤ p) : parent q z (index q z p) = p := by
  unfold parent index;split <;> simp <;> omega

theorem index_parent (q z i : ℕ) (h : q < z) : index q z (parent q z i) = i := by
  unfold parent index;split <;> simp <;> (try split) <;> omega

def relative (q z : ℕ) (c : Column) : SignedCol :=
  c.map (fun e => (Int.ofNat (index q z e.1),.empty))

def absolute (q z : ℕ) (c : SignedCol) : Column :=
  c.map (fun e => (parent q z e.1.toNat,.empty))

/-- 骨架内初始两列依然保留。 -/
def core (q z : ℕ) (T : Stack) : Forest :=
  BT.encode ⟨[] :: [(0,.empty),(0,.empty)] :: T.map (relative q z)⟩

def inner (q z : ℕ) (b : Forest) : Stack :=
  ((BT.decode b).cols.drop 2).map (absolute q z)

/-- 逐槽排除非空附高，逐列排除低包边界和弱区。父号上界由 readCore 中的 fan 判据保证。 -/
def keepRow (q z : ℕ) (c : Column) : Bool :=
  match c with
  | (u,_)::(v,_)::_ => decide (q ≤ v ∧ (u = z → q < v)) &&
      c.all (fun e => decide (e.2 = Tree.empty ∧ (e.1 = q ∨ z ≤ e.1)))
  | _ => false

theorem inner_core {q z : ℕ} {T : Stack} (h : T.all (keepRow q z) = true) :
    inner q z (core q z T) = T := by
  rw [inner,core,BT.decode_encode]
  change (T.map (relative q z)).map (absolute q z) = T
  rw [List.map_map];refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
  intro c m
  have k := List.all_eq_true.mp h c m
  unfold keepRow at k;split at k
  · simp only [Bool.and_eq_true] at k
    have v := k.2
    simp only [Function.comp_apply,absolute,relative,List.map_map]
    refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
    intro e l
    obtain ⟨a,f⟩ := of_decide_eq_true (List.all_eq_true.mp v e l)
    simp [parent_index q z _ f,←a]
  contradiction

theorem keep_all (n : ℕ) : (kept n).all (keepRow 1 2) = true := by
  apply List.all_eq_true.mpr
  intro c m;rcases List.mem_cons.mp m with rfl|m
  · rfl
  rw [(List.mem_replicate.mp m).2];rfl

def skeleton (n : ℕ) := BT.frame.body (R5ZEvenBT.head n)

abbrev signed (p k : ℕ) : SignedCol := List.replicate k (Int.ofNat p,.empty)

theorem chain (n r : ℕ) (s : Forward) (h : key s 2 = 2) (l : 2 < s.length) :
    (read false s r (List.replicate n (bar 2 2))).1.cols = List.replicate n (signed 2 2) := by
  induction n generalizing r s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,read_cons,List.replicate_succ]
    change signed (key s 2) 2 :: (read false (s ++ [some r]) (r+1) (List.replicate n (bar 2 2))).1.cols = _
    rw [h,ih _ _ _ (by simp;omega)]
    simpa only [key,List.getElem?_append_left l] using h

theorem skeleton_eq (n : ℕ) : skeleton n = core 1 2 (kept n) := by
  have g : (zones (R5ZEvenBT.head n)).1.cols =
      [] :: signed 0 2 :: signed 1 3 :: List.replicate n (signed 2 2) := by
    rw [R5ZEvenBT.encoded]
    change (read false [] 0 ([] :: R5ZFan.doubleRoot :: bar 1 3 :: List.replicate n (bar 2 2))).1.cols = _
    rw [read_cons]
    change [] :: (read false [some 0] 1 (R5ZFan.doubleRoot :: bar 1 3 :: List.replicate n (bar 2 2))).1.cols = _
    rw [read_cons]
    change [] :: signed 0 2 :: (read false [some 0,some 1] 2 (bar 1 3 :: List.replicate n (bar 2 2))).1.cols = _
    rw [read_cons]
    change [] :: signed 0 2 :: signed 1 3 ::
      (read false [some 0,some 1,some 2] 3 (List.replicate n (bar 2 2))).1.cols = _
    rw [chain n 3 _ rfl (by decide)]
  change BT.encode (zones (R5ZEvenBT.head n)).1 = _
  rw [core,BT.encode,g,kept,pairs,List.map_cons,List.map_replicate];rfl

theorem recovered (n : ℕ) : inner 1 2 (skeleton n) = kept n := by
  rw [skeleton_eq];exact inner_core (keep_all n)

theorem compressed (n m : ℕ) :
    bCodec.compressTip m two (skeleton n) [] = some (R5ZEvenBT.head n,[]) ∧
    bCodec.expandTip m two (R5ZEvenBT.head n) [] = some (skeleton n,[]) := by
  have v : values (R5ZEvenBT.head n) = [] := by rw [values_eq,R5ZEvenBT.names_head]
  have a := R5ZZoneBTRun.identity (R5ZEvenBT.real n).1
  rw [v] at a
  constructor
  · change (BT.frame.install (BT.frame.body (R5ZEvenBT.head n)) []).bind
      (fun h => some (h,[])) = _
    rw [BT.install_body,a];rfl
  change (R5Z.Cantor.Named.demote forests (book forests m ([] : List ℕ)) (values (R5ZEvenBT.head n))).bind
    (fun ts => (ts.mapM (rebuildAt (fetch R5ZTipStruct.Tip.k []) 2)).bind
      (fun w => some (skeleton n,w))) = _
  rw [v];rfl

end R5ZEvenBody
