import R5ZEvenFamilyCut
import R5ZSelfTermInitial
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace R5ZEvenFamily
open R5Z R5Z.Fee R5Z.Outer R5ZStableScanY R5ZStableEntryY R5ZZoneYRun R5ZTipDescent
open R5ZEvenBT (weakTrees)
open R5Series.Figure.Affine (num)
open OmegaY.Normalization.Scale Table

/-- 每个孩子单独闭合，且对父 2 和父 3 的最高格均为第二行。 -/
def leaf (y : Y) (i : ℕ) : Option YTree :=
  if num y i = 13 ∧ ystop y i = i+1 ∧ cell y i 2 = some secondRow ∧
      cell y i 3 = some secondRow then some evenTree else none

/-- 仅追加单根的最低偶孩子族。根与切口取自旧扫描，孩子按实列依次读。 -/
def readMany (w : Y) : Option (List YTree) := do
  let y := fullHead w
  guard (w.head? == some 4 && visibleRoots w == [3] && num y 3 == 8 &&
         outerStop y 3 == 4 && ystop y 3 == y.length)
  let a ← amount y 3
  let ts ← (List.range' 4 (y.length-4)).mapM (leaf y)
  return [charged 0 (charges [a]) (.mk ts [])]

theorem grouped (n : ℕ) :
    [charged 0 (charges [(0,0)]) (.mk (List.replicate n evenTree) [])] = weakTrees n := by
  let p := fun t : YTree => decide (2*0+1 < grade t)
  have u : (List.replicate n evenTree).takeWhile p = List.replicate n evenTree ∧
      (List.replicate n evenTree).dropWhile p = [] := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih => simp [List.replicate_succ,show p evenTree = true from rfl,ih]
  rw [charged,u.1,u.2];rfl

theorem leaves {y : Y} {xs : List ℕ} {ts : List YTree} (h : xs.mapM (leaf y) = some ts) :
    ts = List.replicate xs.length evenTree := by
  induction xs generalizing ts with
  | nil => exact (Option.some.inj h).symm
  | cons i xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨t,g,r,k,rfl⟩ := h
    unfold leaf at g
    split at g
    · cases g;rw [ih k,List.length_cons,List.replicate_succ]
    contradiction

theorem shape {w : Y} {ts : List YTree} (e : readMany w = some ts) :
    ts = weakTrees ((fullHead w).length-4) := by
  simp only [readMany,guard,Option.bind_eq_bind,Option.pure_def] at e
  split at e
  next h =>
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    rw [amount,if_pos h.1.1.2,Option.bind_some,Option.bind_some,Option.bind_eq_some_iff] at e
    obtain ⟨t,k,r⟩ := e
    cases r
    rw [leaves k,List.length_range',grouped]
  contradiction

theorem inner {w : Y} {ts : List YTree} {m : ℕ} (e : readMany w = some ts) :
    ∀ t ∈ ts, TreeOK yCodec m (· = [4]) t := by
  rw [shape e]
  rw [weakTrees,List.forall_mem_singleton]
  refine tree (odd (List.forall_mem_singleton.mpr bare) ?_) bare
  intro t i
  rw [(List.mem_replicate.mp i).2]
  exact tree (R5ZTipDescent.even (h:=[4]) (atoms:=[]) rfl rfl (by simp)) bare
end R5ZEvenFamily
