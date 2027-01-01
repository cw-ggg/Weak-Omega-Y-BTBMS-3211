import R5ZStableSeedsOuter

/-! 仅识别本族的两端。弱侧实际读树，两侧实际换树。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5ZStableSeeds
open R5Z.Cantor.Queries
open R5ZStableScanY (line line_read line_swap tower unitTree one go yCodec bCodec read recover)
open R5ZTipStruct (Tree forest resolveTrees)
open R5TriProbe (L R node)
open Heads (Forward Backward fromY fromBT)
open LiftRun (toB toY)
open R5Translator (EqualRank)
open BTBMS (Forest)
open OmegaY.PTO (b omegaType)

def units (k : ℕ) := unitTree (.empty : Forest) one k

theorem route (k : ℕ) (r : Forward) (s : Backward) :
    read (line k) = some [tower k] ∧
    resolveTrees yCodec bCodec (go r) (line k) 5 [tower k] = some ([],[units k]) ∧
    forest bCodec yCodec (R5ZStableScanY.back s) 0 5 [units k] = some ([],[tower k]) := by
  have p := line_swap r s k
  rw [line_read,Option.bind_some] at p
  exact ⟨line_read k,p⟩

/-- 只在 `route` 给出的单棵树上使用。 -/
def emit : List (Tree Forest) → Option Forest
  | [.mk (.odd 0 [(0,.mk xs _)] []) (.mk [] _)] => some (headB xs.length)
  | _ => none

def forward : Forward := fun w =>
  let k := w[1]?.getD 0 - 9
  if w = line k then
    ((read w).bind (resolveTrees yCodec bCodec (go (fun _ => none)) w 5)).bind fun p => emit p.2
  else none

def index : Forest → ℕ
  | .node [_,[(_, .node cs)]] => cs.length - 1
  | _ => 0

def backward : Backward := fun d =>
  let k := index d
  if d = headB k then
    (forest bCodec yCodec (R5ZStableScanY.back (fun _ => none)) 0 5 [units k]).bind fun p =>
      p.2.head?.bind recover
  else none

theorem index_head (k : ℕ) : index (headB k) = k := by simp [index,headB,core]

theorem forward_head (k : ℕ) : forward (line k) = some (headB k) := by
  have z : (line k)[1]?.getD 0 - 9 = k := by simp [line]
  rw [forward];simp only [z,↓reduceIte,(line_swap (fun _ => none) (fun _ => none) k).1,
    Option.bind_some,unitTree,emit,List.length_replicate]

theorem backward_head (k : ℕ) : backward (headB k) = some (line k) := by
  have p := R5ZStableScanY.line_back k
  rw [line_read,Option.bind_some] at p
  rw [backward];simp only [index_head,↓reduceIte,(route k forward (fun _ => none)).2.2,
    Option.bind_some];exact p

theorem run (k : ℕ) : fromY (toB forward) [1,k+3] = some (L k) ∧
    fromBT (toB forward) (toY backward) (L k) = some [1,k+3] ∧ EqualRank [1,k+3] (L k) :=
  outer (forward_head k) (backward_head k)

theorem three : fromY (toB forward) [1,3] = some (L 0) ∧
    fromBT (toB forward) (toY backward) (L 0) = some [1,3] ∧ EqualRank [1,3] (L 0) := run 0

theorem four : fromY (toB forward) [1,4] = some (L 1) ∧
    fromBT (toB forward) (toY backward) (L 1) = some [1,4] ∧ EqualRank [1,4] (L 1) := run 1

theorem rank (k : ℕ) : b (k+1) = R (node k) := by
  obtain ⟨x,y,e,f,h⟩ := R5Z.Scale.seed k
  have i : x = OmegaY.PTO.root (k+1) := R5Z.Roots.raw_injective e
  have j : y = node k := Subtype.ext (Subtype.ext f)
  rw [i,j] at h;exact h

theorem cofinal {a : Ordinal.{0}} (l : a < omegaType) :
    ∃ k, a < R (node k) ∧ R (node k) < omegaType ∧
      fromY (toB forward) [1,k+3] = some (L k) ∧
      fromBT (toB forward) (toY backward) (L k) = some [1,k+3] ∧ EqualRank [1,k+3] (L k) := by
  rw [OmegaY.PTO.omegaType_eq,Ordinal.lt_iSup_iff] at l
  obtain ⟨k,g⟩ := l
  refine ⟨k,g.trans_eq (rank k),?_,run k⟩
  rw [←rank,OmegaY.PTO.omegaType_eq]
  exact ((rank k).trans_lt ((R5TriProbe.increasing_L (Nat.lt_succ_self k)).trans_eq
    (rank (k+1)).symm)).trans_le (Ordinal.le_iSup (fun j => b (j+1)) (k+1))
end R5ZStableSeeds
