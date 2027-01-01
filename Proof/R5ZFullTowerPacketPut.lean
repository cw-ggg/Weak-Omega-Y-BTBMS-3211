import R5ZFullTowerPacketRead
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

inductive Writes : ℕ → ℕ → List ℕ → List BTree → Stack → Prop where
  | nil {z u p} : Writes z u p [] []
  | node {z u p a j cs raw c hs T} :
      p[j]? = some a → cs.mapM (pack z (p.take (j+1))) = some raw →
      StackRun [(u,Tree.empty),(a,Tree.empty)] raw c →
      Writes (z+1) z (p.take (j+1) ++ [z]) hs T →
      Writes z u p [.mk (.odd j cs hs) vacuum] (c::T)

def putStep (next : ℕ → ℕ → List ℕ → List BTree → Option Stack)
    (z u : ℕ) (p : List ℕ) : List BTree → Option Stack
  | [] => some []
  | [.mk (.odd j cs hs) (.mk [] v)] => do
    guard (v = Tree.empty)
    let a ← p[j]?
    let active := p.take (j+1)
    let raw ← cs.mapM (pack z active)
    let c := raw.foldl push [(u,Tree.empty),(a,Tree.empty)]
    return c :: (← next (z+1) z (active ++ [z]) hs)
  | _ => none

def put : ℕ → ℕ → ℕ → List ℕ → List BTree → Option Stack :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List BTree → Option Stack)
    (fun _ _ _ ts => if ts.isEmpty then some [] else none) (fun _ => putStep)

theorem put_step (m : ℕ) : put (m+1) = putStep (put m) := rfl

variable {z u i j m n fuel : ℕ} {p : List ℕ} {T : Stack} {ts : List BTree}

theorem Writes.run (w : Writes z u p ts T) (h : T.length ≤ fuel) : put fuel z u p ts = some T := by
  induction w generalizing fuel with
  | nil => cases fuel <;> rfl
  | node get pay stack _ ih =>
    cases fuel with
    | zero => simp at h
    | succ fuel =>
      rw [put_step,vacuum,putStep]
      simp only [guard,if_true,Option.pure_def,Option.bind_eq_bind,Option.bind_some,get,pay,
        stack_eval stack,ih (Nat.le_of_succ_le_succ h)]

theorem Writes.unique {U : Stack} (a : Writes z u p ts T) (b : Writes z u p ts U) : T = U :=
  Option.some.inj ((a.run (Nat.le_max_left _ _)).symm.trans (b.run (Nat.le_max_right _ _)))

theorem rows_length (i m : ℕ) : (rows i m).length = m+1 := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => rw [rows_succ,List.length_cons,ih]

theorem write_branch (e : i+m+1 = n) (h : 0 < i+m) :
    Writes (i+1) i (path i) (branch n (m+1) i) (rows i m) := by
  induction m generalizing i with
  | zero =>
    rw [Nat.add_zero] at e h;subst n
    rw [rows_zero]
    have pay : (fees (i+1) i).mapM (pack (i+1) ((path i).take (i+1))) = some (row i (i-1) true) := by
      rw [take_path,fees_end,row_end h];exact map_end (pack_pair i) (pack_last i) _
    exact .node (lookup i) pay (stack_row h) .nil
  | succ m ih =>
    have t := ih (i:=i+1) (by omega) (by omega)
    rw [←next_path,←take_path i] at t
    rw [rows_succ]
    have pay : (fees n i).mapM (pack (i+1) ((path i).take (i+1))) = some (cap i) := by
      rw [take_path,fees_more (by omega)];exact map_run (pack_pair i) _
    exact .node (lookup i) pay (stack_cap i i) t

end R5ZFullTowerPacket
