import R5ZStableScanY
import R5ZYLiftPositionNative
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 16000
namespace R5ZYLiftPosition
open OmegaY.Normalization.Scale Machine
open OmegaY.Expansion.Dynamics (Expr)
open R5Z
open R5Z.Fee.Pieces.Forest.Relative.Cert (test bit verified weightCheck digits)
open R5Z.StrongRun R5Z.LetterRun

/-- 自然数词的末列。k 为已有锚数，d 为新增的自由地址数。 -/
def stem (k : ℕ) := Addr.sky.tip k 0
def extra (k : ℕ) := Addr.sky.tip k 1
def prior (k : ℕ) : Col := (List.range k).map fun i => (stem i,k)
def fixedPart (k : ℕ) : Col := prior k ++ [(stem k,k),(extra k,k)]
def roots (k : ℕ) : Col := prior k ++ [(stem k,k)]
def fixedTail (k : ℕ) : Col := (List.range k).reverse.flatMap fun i => roots i
def finish (k d : ℕ) : Col := prior (k+1) ++ [((extra k).tip (k+1) 0,k+1),(extra k,k+1)] ++
  ((List.range d).map fun i => (Addr.sky.tip (k+1) i,k+1)) ++ fixedPart k ++ fixedTail k

def grid (k d : ℕ) : Sheet :=
  let u := [[]] ++ ((List.range k).map fun i => roots i ++ fixedTail i) ++
    [fixedPart k ++ fixedTail k,finish k d]
  ⟨k+3,fun j => u[j]?.getD []⟩

def fee (k : ℕ) (p : Bit) :=
  if p.2 ≤ k then if p.2 = 2 ∧ p.1 = stem 0 then 2 else 1
  else if p.1 = stem 0 then [2,3,5][k]?.getD 1
  else if p.1 = stem 1 then k+1
  else if p.1 = extra k ∨ p.1 = stem (k+1) ∨ p.1 = extra (k+1) then 1 else 2

def values (k d : ℕ) := match k with
  | 0 => [1,3,8+d]
  | 1 => [1,2,5,13+d]
  | _ => [1,2,4,9,22+d]

theorem checked (k d : ℕ) (hk : k ≤ 2) (hd : d ≤ 2) :
    ∃ s : Expr, s.val = values k d ∧ (code s).bit = bit (grid k d).cols ∧
      Records (code s) (grid k d) := by
  have ka : k=0 ∨ k=1 ∨ k=2 := by omega
  have da : d=0 ∨ d=1 ∨ d=2 := by omega
  have v : ∀ j, test (grid k d).cols (k+3) j := by
    intro j
    by_cases h : j < k+3
    · have a : (List.range (k+3)).all (test (grid k d).cols (k+3)) := by
        rcases ka with rfl|rfl|rfl <;> rcases da with rfl|rfl|rfl <;> decide +kernel
      exact List.all_eq_true.mp a _ (List.mem_range.mpr h)
    have b : (grid k d).cols j = [] := by
      simp only [grid]
      rw [List.getElem?_eq_none (by simp;omega)];rfl
    simp [test,Fee.Pieces.Forest.Relative.Cert.domTest,b]
  have w : ∀ j ∈ List.range (k+3), weightCheck (grid k d).cols (fee k) j = true ∧
      ((grid k d).cols j).Nodup := by
    rcases ka with rfl|rfl|rfl <;> rcases da with rfl|rfl|rfl <;> decide +kernel
  obtain ⟨T,t,l,o⟩ := verified v
  obtain ⟨s,rfl⟩ := o.represent
  refine ⟨s,?_,t,l.symm,?_⟩
  · rw [digits t ((code_n _).symm.trans l) (W:=fee k) (by simpa using w) rfl]
    rcases ka with rfl|rfl|rfl <;> rcases da with rfl|rfl|rfl <;> decide +kernel
  intro j _ h i;rw [t];rfl

theorem row_unique {s : Expr} {R S : Sheet} (r : Records (code s) R) (t : Records (code s) S) :
    rows R = rows S := by
  rw [rows,rows,r.len,t.len]
  apply List.map_congr_left
  intro j hj
  apply List.map_congr_left
  intro i _
  exact Letter.slot_unique (strength_slot (r.shows (List.mem_range.mp hj)) i)
    (strength_slot (t.shows (List.mem_range.mp hj)) i)

theorem source_grid {k d : ℕ} (hk : k ≤ 2) (hd : d ≤ 2) {w : List ℕ}
    (e : changeLast Nat.pred w = values k d) : rows (source w) = rows (grid k d) := by
  obtain ⟨s,t,_,r⟩ := checked k d hk hd
  rw [source,e,←t];exact row_unique (quickInput_ok s) r

theorem decode_grid {k d : ℕ} (hk : k ≤ 2) (hd : d ≤ 2) :
    LetterRun.decode (rows (grid k d)) = values k d := by
  obtain ⟨s,t,_,r⟩ := checked k d hk hd
  exact (decode_rows r).trans t

/-- 去重缓存中的排列及重数均不影响还原。 -/
theorem strong_by_rows {s : Expr} (p : Letter.NoTwo s) :
    strong s.val = changeLast Nat.succ (LetterRun.decode (moveTable (rows (source s.val)))) := by
  obtain ⟨t,⟨x,u⟩,_⟩ := Letter.open_exists p
  obtain ⟨_,_,r,v,a0,b0,z,_⟩ := predecessors u
  have e : changeLast Nat.pred s.val = r.val := by rw [a0,changeLast_append];exact b0.symm
  have l : ¬ (2 ∈ s.val ∨ s.val.length ≤ 1) := not_or_intro p.high p.wide.not_ge
  have f : Records (code v) (insertRoot (source s.val)) := by
    rw [source,e];exact z.records (quickInput_ok r)
  rw [strong,if_neg l,openWord,←open_rows p,decode_rows f,readQuick_eq,f.cache.read]
end R5ZYLiftPosition
