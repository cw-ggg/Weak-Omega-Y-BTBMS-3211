import R5ZFullTowerPacketStack
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFullTowerPacket
open BTBMS R5Z R5Z.HistStart.Bare
open R5Z.PhysBT (forest Stack below)
open R5ZStableInflate (BPacket BTree Charges)
open R5ZStableCrownBT (Pad Prune Smaller)
open R5ZStableScanY (plain one charged grade)
open R5ZStableLineBT (count plainBit plain_iff)
open R5ZFullPairRank (pair endSlot row)
open R5ZFullReadY (forestB delta vacuum tower tower_succ batchFee)

/-- 只读首槽正高且 bend 到底的链。实父为 u，当前绝对列号 z。 -/
inductive Reads : ℕ → ℕ → List ℕ → Stack → List BTree → Prop where
  | nil {z u p} : Reads z u p [] []
  | node {z u p j c T cs hs} :
      Pad u c u c →
      u ∈ p → j = p.idxOf u → PhysBT.body z T = forest T →
      c.mapM (unpack z (p.take (j+1))) = some cs →
      Reads (z+1) z (p.take (j+1) ++ [z]) T hs →
      Reads z u p (c::T) [charged j cs (.mk hs Tree.empty)]

def readStep (next : ℕ → ℕ → List ℕ → Stack → Option (List BTree))
    (z u : ℕ) (p : List ℕ) : Stack → Option (List BTree)
  | [] => some []
  | c :: tail => do
    let (a,h) ← c.head?
    guard (a = u ∧ h ≠ Tree.empty ∧ a ∈ p ∧ PhysBT.body z tail = forest tail)
    let j := p.idxOf a
    let active := p.take (j+1)
    let cs ← c.mapM (unpack z active)
    let hs ← next (z+1) z (active ++ [z]) tail
    return [charged j cs (.mk hs Tree.empty)]

def packet : ℕ → ℕ → ℕ → List ℕ → Stack → Option (List BTree) :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → Stack → Option (List BTree))
    (fun _ _ _ t => if t.isEmpty then some [] else none) (fun _ => readStep)

theorem packet_step (m : ℕ) : packet (m+1) = readStep (packet m) := rfl

variable {z u i j m n : ℕ} {p : List ℕ} {T : Stack} {ts : List BTree}

theorem Reads.run (r : Reads z u p T ts) : packet T.length z u p T = some ts := by
  induction r with
  | nil => rfl
  | @node z u p j c T cs hs pad mem idx body pay _ ih =>
    subst j
    cases pad with
    | zero h =>
      rw [List.length_cons,packet_step,readStep,List.head?_cons]
      simp only [Option.bind_eq_bind,Option.bind_some,guard,h,mem,body,ne_eq,not_false_eq_true,
        and_self,if_true,Option.pure_def,pay,ih]

theorem under_rows (h : z ≤ i) (m : ℕ) : PhysBT.body z (rows i m) = forest (rows i m) := by
  unfold PhysBT.body forest
  induction m generalizing i with
  | zero =>
    rw [rows_zero,row,List.replicate_succ,List.cons_append,List.takeWhile_cons,if_pos]
    · rfl
    exact decide_eq_true h
  | succ m ih =>
    rw [rows_succ,List.takeWhile_cons,if_pos]
    · exact congrArg (fun t => forest (cap i :: t)) (Tree.node.inj (ih (i:=i+1) (by omega)))
    rw [cap,List.replicate_succ];exact decide_eq_true h

theorem read_branch (e : i+m+1 = n) (h : 0 < i+m) :
    Reads (i+1) i (path i) (rows i m) (branch n (m+1) i) := by
  induction m generalizing i with
  | zero =>
    rw [Nat.add_zero] at e h;subst n
    rw [rows_zero,row_end h]
    have first : ∃ c, (List.replicate i (pair i) ++ [slot i]) = pair i :: c := by
      cases i with
      | zero => contradiction
      | succ i => rw [List.replicate_succ,List.cons_append];exact ⟨_,rfl⟩
    have pay := map_end (unpack_pair i) (unpack_last i) i
    rw [←fees_end] at pay
    obtain ⟨c,s⟩ := first;rw [s] at pay ⊢
    exact .node (.zero (by simp [Tree.empty])) (member i)
      (index i).symm rfl (by rw [take_path];exact pay) .nil
  | succ m ih =>
    have t := ih (i:=i+1) (by omega) (by omega)
    have pay : (cap i).mapM (unpack (i+1) (path i)) = some (fees n i) := by
      rw [fees_more (by omega)];exact map_run (unpack_pair i) _
    rw [rows_succ]
    have s : cap i = pair i :: List.replicate i (pair i) := List.replicate_succ
    have cut : branch n (m+2) i = [charged i (fees n i) (.mk (branch n (m+1) (i+1)) Tree.empty)] := by
      rw [branch,tower_succ,branch,tower_succ,charged,List.takeWhile_cons,List.dropWhile_cons,
        if_pos,if_pos] <;> first | rfl | exact decide_eq_true (show 2*i+1 < 2*(i+1)+1 by omega)
    rw [cut,s];rw [s] at pay
    exact .node (.zero (by simp [Tree.empty])) (member i)
      (index i).symm (under_rows le_rfl _) (by rw [take_path];exact pay)
      (by rw [take_path,next_path];exact t)

end R5ZFullTowerPacket
