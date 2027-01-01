import R5ZYLiftPositionGrid
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace R5ZYLiftPosition
open OmegaY.Normalization.Scale
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
open R5Z R5Z.StrongRun R5Z.LetterRun
open R5ZStableY R5ZZoneYRun R5ZHeadWF
open R5Z.Cantor.Queries (Heads.Forward LiftRun.toB)
noncomputable section

def sourceAt (d : ℕ) := [1,3,9+d]
def block (d : ℕ) := [4,9,23+d]
def point (p : Bool) : GeneratedExpr := if p then weak 2 else R5ZChain.HZY.nine

theorem point_word (p : Bool) : (point p).val.val = sourceAt p.toNat := by
  cases p
  · exact R5ZChain.HZY.nine_word
  exact second.2

theorem high (p : Bool) : Letter.NoTwo (point p).val := by
  constructor <;> try unfold len
  all_goals rw [point_word]; cases p <;> decide

theorem actual_strong (p : Bool) : strong (sourceAt p.toNat) = [1,2,5,14+p.toNat] := by
  have e := strong_by_rows (high p)
  rw [point_word] at e
  have h : p.toNat ≤ 2 := by cases p <;> decide
  have g : moveTable (rows (grid 0 p.toNat)) = rows (grid 1 p.toNat) := by
    cases p <;> decide +kernel
  rw [e,source_grid (k:=0) (by decide) h (by cases p <;> rfl),g,decode_grid (by decide) h]
  cases p <;> rfl

theorem actual_cap (p : Bool) : capY [1,2,5,14+p.toNat] = block p.toNat := by
  have h : p.toNat ≤ 2 := by cases p <;> decide
  have g : capTable (rows (grid 1 p.toNat)) = rows (grid 2 p.toNat) := by cases p <;> decide +kernel
  rw [capY,source_grid (k:=1) (by decide) h (by cases p <;> rfl),g,decode_grid (by decide) h]
  cases p <;> rfl

theorem actual_entry (p : Bool) : Letter.Epsilon (point p).val ∧
    entry (point p).val.val = [block p.toNat] ∧ Letter.Entry (point p).val [block p.toNat] := by
  have e := (high p).epsilon (point p).property
  have r : entry (point p).val.val = [block p.toNat] := by
    rw [point_word,entry,actual_strong]
    have q : ([1,2,5,14+p.toNat] : List ℕ).idxOf 4 = 4 := by cases p <;> rfl
    rw [letters,q]
    change [capY [1,2,5,14+p.toNat]] = _
    rw [actual_cap]
  exact ⟨e,r,(LetterRun.graph e).mp r⟩

theorem actual_head (p : Bool) : treeHead (block p.toNat) = block p.toNat ∧
    yFace.Fin (block p.toNat) ∧ stable (block p.toNat) = true := by
  have e : treeHead (block p.toNat) = block p.toNat := by cases p <;> decide +kernel
  obtain ⟨a,_,b⟩ := actual_entry p
  have r := (from_entry a b List.mem_cons_self).1
  rw [e] at r
  refine ⟨e,⟨r,?_⟩,by cases p <;> decide +kernel⟩
  intro v h
  change v ∈ supportLeaves (block p.toNat) at h
  rw [show supportLeaves (block p.toNat) = [] by cases p <;> rfl] at h
  contradiction

open OmegaY OmegaY.Expansion OmegaY.Expansion.Dynamics OmegaY.Geometry.Frame

theorem weak_grows {n i j : ℕ} (lt : i < j) (h : j < (b n).length) :
    (b n)[i] < (b n)[j] := by
  let s := (weak n).val
  have r : expandDiagram [1,1+3] n = .ok (diagram s) := next_diagram_run (seed 2) n
  obtain ⟨w,u⟩ := PTO.Public.supply r
  have l := h
  rw [(sizes n).2] at l
  let x : Fin (ofMountain (diagram s)).width := ⟨i,by omega⟩
  let y : Fin (ofMountain (diagram s)).width := ⟨j,by omega⟩
  have t := ((u.paths (show x < y from lt) (u.bottom_at x)
    (Nat.zero_le 1)).bottom_segment u.normal).smaller
  rw [R5PointWeak.bottom_val (diagram_build s) u.normal x (List.getElem?_eq_getElem (lt.trans h)),
    R5PointWeak.bottom_val (diagram_build s) u.normal y (List.getElem?_eq_getElem h)] at t
  exact t

theorem weak_high {n : ℕ} (hn : 1 ≤ n) : Letter.NoTwo (weak n).val := by
  obtain ⟨xs,e⟩ := (nested hn).2
  rw [small.2.2.2] at e
  have all : ∀ z ∈ xs, 3 < z := by
    intro z m
    obtain ⟨i,l,rfl⟩ := List.getElem_of_mem m
    have k : i+2 < (b n).length := by rw [←e];simp;omega
    have r := weak_grows (show 1 < i+2 by omega) k
    simpa [←e,Nat.add_comm] using r
  change [1,3] ++ xs = (weak n).val.val at e
  constructor
  · unfold len;rw [←e];simp
  · rw [←e];simp;intro h;have := all 1 h;omega
  rw [←e];simp;intro h;have := all 2 h;omega

theorem epsilon {n : ℕ} (hn : 1 ≤ n) : Letter.Epsilon (weak n).val :=
  (weak_high hn).epsilon (weak n).property

theorem blocks_order {i j : ℕ} (hi : 1 ≤ i) (h : i < j) :
    entry (b i) < entry (b j) :=
  (LetterRun.order (epsilon hi) (epsilon (hi.trans h.le))).mp (increasing.2.1 h)
end
end R5ZYLiftPosition
