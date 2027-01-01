import R5ZFullTowerPacketDomain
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

def checkFees (i : ℕ) (more : Bool) (cs : Charges) : Bool :=
  decide (cs.map kind = (List.replicate i true ++ [more]).map (fun b => some (i,b)))

theorem check_more {i n : ℕ} (lt : i+1 < n) (cs : Charges) :
    checkFees i true cs = true ↔ cs = fees n i := by
  rw [checkFees,decide_eq_true_eq,kind_map,fees_more lt,←List.replicate_succ',List.map_replicate];rfl

theorem check_end (i : ℕ) (cs : Charges) :
    checkFees i false cs = true ↔ cs = fees (i+1) i := by
  rw [checkFees,decide_eq_true_eq,kind_map,fees_end,List.map_append,List.map_replicate];rfl

/-- 单根、空低包、层号与价形检查。仅剩末层时返回零。 -/
def measureStep (next : ℕ → List BTree → Option ℕ) (i : ℕ) : List BTree → Option ℕ
  | [.mk (.odd j cs hs) (.mk [] v)] =>
    if j = i ∧ v = Tree.empty ∧ checkFees i (!hs.isEmpty) cs then
      if hs.isEmpty then if 0 < i then some 0 else none
      else (next (i+1) hs).map (·+1)
    else none
  | _ => none

def measure : ℕ → ℕ → List BTree → Option ℕ :=
  Nat.rec (motive := fun _ => ℕ → List BTree → Option ℕ) (fun _ _ => none) (fun _ => measureStep)

theorem measure_step (f : ℕ) : measure (f+1) = measureStep (measure f) := rfl

variable {ts : List BTree} {i m n f : ℕ}

theorem measured (e : i+m+1 = n) (h : 0 < i+m) (b : m+1 ≤ f) :
    measure f i (branch n (m+1) i) = some m := by
  induction m generalizing i f with
  | zero =>
    rw [Nat.add_zero] at e h;subst n
    cases f with
    | zero => omega
    | succ f =>
      have c := (check_end i (fees (i+1) i)).mpr rfl
      change measureStep (measure f) i [.mk (.odd i (fees (i+1) i) []) vacuum] = _
      rw [vacuum,measureStep,if_pos ⟨rfl,rfl,c⟩,List.isEmpty_nil,if_pos rfl,if_pos h]
  | succ m ih =>
    cases f with
    | zero => omega
    | succ f =>
      have c := (check_more (i:=i) (n:=n) (by omega) (fees n i)).mpr rfl
      have t := ih (i:=i+1) (f:=f) (by omega) (by omega) (by omega)
      change measureStep (measure f) i [.mk (.odd i (fees n i) (branch n (m+1) (i+1))) vacuum] = _
      rw [vacuum,measureStep,if_pos ⟨rfl,rfl,c⟩,if_neg (by exact Bool.false_ne_true),t];rfl

theorem measure_sound (g : measure f i ts = some m) :
    m+1 ≤ f ∧ 0 < i+m ∧ ts = branch (i+m+1) (m+1) i := by
  induction f generalizing i m ts with
  | zero => contradiction
  | succ f ih =>
    rw [measure_step] at g;unfold measureStep at g
    split at g
    · next j cs hs v =>
      split at g
      · next a =>
        obtain ⟨rfl,rfl,c⟩ := a
        split at g
        · next e =>
          rw [List.isEmpty_iff.mp e] at c ⊢
          split at g
          · next h =>
            cases g
            rw [(check_end _ _).mp c]
            exact ⟨by omega,h,rfl⟩
          contradiction
        next e =>
          obtain ⟨k,u,rfl⟩ := Option.map_eq_some_iff.mp g
          obtain ⟨l,h,rfl⟩ := ih u
          have r := (check_more (i:=j) (n:=j+(k+1)+1) (by omega) cs).mp c
          rw [r,show j+1+k+1 = j+(k+1)+1 by omega]
          exact ⟨by omega,by omega,rfl⟩
      contradiction
    contradiction

end R5ZFullTowerPacket
