import R5WBlocksBook
import R5WHistoryPhysical

/-! Local coordinates carry a whole layer, its absolute base, and a local column. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WPool
open R5WInternal R5WCode R5WBlocks OneY.PairPTO.ACA Classical R5KProgram
open scoped R5WBlocks.Standard
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m) {f g t : Raw.Func}

def site (y b i : N) := R.pair (R.pair y b) i
abbrev layer (z : N) := R.left (R.left z)
abbrev bottom (z : N) := R.right (R.left z)
abbrev number (z : N) := add R (bottom R z) (R.right z)
abbrev raw (z : N) := R.pair (layer R z) (R.right z)

theorem site_pr (y : Raw.PR f) (b : Raw.PR g) (i : Raw.PR t) :
    Raw.PR (fun A z => site A (f A z) (g A z) (t A z)) := (y.pair b).pair i

def present (z k : N) :=
  let y := layer R z
  let i := R.right z
  let s := add R i k
  s < len R y ∧ ((roots.sees R y i ∧ active R (raw R z) k) ∨
    (¬roots.sees R y i ∧ ∀ j < R.S s, i < j → R.zero < len R (get R y j) ∧
      number R z < R.left (get R (get R y j) R.zero)))

theorem present_pr : R5WInternal.Reads (fun A => present A) := by
  intro _ _ z k
  have y := z.left.left
  have i := z.right
  have s := add_pr i k
  have p := roots.test.pre (y.pair i)
  have j := Raw.PR.id.right
  have c := get_pr (y.comp Raw.PR.id.left) j
  have r := (add_pr z.left.right i).comp Raw.PR.id.left
  have a := ((i.comp Raw.PR.id.left).lt j).imp ((Raw.PR.zero.lt (len_pr c)).and
    (r.lt (get_pr c Raw.PR.zero).left))
  refine ((s.lt (len_pr y)).and ((p.and (active_pr (y.pair i) k)).or
    (p.neg.and (a.allBound s.succ)))).of_iff ?_
  intro M _ _ V B v
  simp only [present,Scan.sees,raw,number,bottom,layer,B.left_pair,B.right_pair]

def moved (z v k : N) := raised R (R.pair (number R v) (colAt R (raw R z) k))

theorem moved_pr (a : Raw.PR f) (b : Raw.PR g) (k : Raw.PR t) :
    Raw.PR (fun A z => moved A (f A z) (g A z) (t A z)) :=
  (show Raw.PR raised from compute_pr _ _).comp ((add_pr b.left.right b.right).pair
    (col_pr (a.left.left.pair a.right) k))

/-- All cleared roots have the same initial empty column. Compare only positive offsets. -/
def CleanLT (z v : N) := ∃ k < len R (layer R v), R.zero < k ∧ present R v k ∧
  (∀ i < k, R.zero < i → present R v i → present R z i ∧ moved R z v i = moved R v z i) ∧
  (¬present R z k ∨ EarlierCol R D (moved R z v k) (moved R v z k))

theorem clean_pr : R5WInternal.Reads (fun A => CleanLT A D) := by
  intro _ _ a b
  have z := a.comp Raw.PR.id.left
  have v := b.comp Raw.PR.id.left
  have k := Raw.PR.id.right
  have pos := Raw.PR.zero.lt k
  have x := z.comp Raw.PR.id.left
  have y := v.comp Raw.PR.id.left
  have pre := (pos.imp ((present_pr y k).imp ((present_pr x k).and
    ((moved_pr x y k).eq (moved_pr y x k))))).allBound k
  have lt := earlier_pr D (moved_pr z v k) (moved_pr v z k)
  refine ((pos.and ((present_pr v k).and (pre.and ((present_pr z k).neg.or lt)))).exBound
    (len_pr b.left.left)).of_iff ?_
  intro M _ _ V B u
  simp only [CleanLT,layer,B.left_pair,B.right_pair]

open TBMS.Native Denumerable

def script (a y b i : Nat) : Lex (Nat → WithBot Column) := toLex fun k =>
  if k = 0 then ↑Column.nil else if present StdM (site StdM y b i) k then
    ↑(TBMSY.BTBMS.NER.Raw.raiseColumn 0 (a-(b+i)) (ofNat Column (get StdM y (i+k)))) else ⊥

/-- Count the columns still available on the current layer, including the root. -/
def remaining : R5WBlocks.Scan where
  hit A z := ¬ A.right z < A.left z
  test := (Raw.PR.id.right.lt Raw.PR.id.left).neg

def charge (z : N) := remaining.count R (R.right z) (len R (layer R z))

theorem charge_pr : Raw.PR (fun A z => charge A z) :=
  remaining.count_pr.comp (Raw.PR.id.right.pair (len_pr Raw.PR.id.left.left))

theorem charge_strict {y i j : N} (b : N) (lt : i < j) (h : j < len R y) :
    charge R (site R y b j) < charge R (site R y b i) := by
  simp only [charge,layer,site,R.left_pair,R.right_pair]
  have stop (a t : N) (l : t ≤ a) : remaining.count R a t = R.zero := by
    suffices g : ∀ s, s ≤ a → remaining.count R a s = R.zero from g t l
    apply induction_num R ((R.M.idFn.le (R.M.K a)).imp ((remaining.admitted R a).eq (R.M.K _)))
    · exact fun _ => remaining.init R a
    intro s ih e
    have l' := (next R).mp e
    have no : ¬remaining.sees R a s := by simp [Scan.sees,remaining,R.left_pair,R.right_pair,l']
    rw [remaining.step,if_neg no,ih l'.le]
  have base : remaining.count R j j < remaining.count R i j := by
    rw [stop j j le_rfl,← stop i i le_rfl]
    exact remaining.strict R (by simp [Scan.sees,remaining,R.left_pair,R.right_pair]) lt
  suffices g : ∀ t, j ≤ t → remaining.count R j t < remaining.count R i t from g _ h.le
  apply induction_num R (((R.M.K j).le R.M.idFn).imp
    ((remaining.admitted R j).lt (remaining.admitted R i)))
  · intro e; rw [← le_antisymm e (zero_le R j)]; exact base
  intro t ih e
  rcases e.eq_or_lt with eq|l
  · rw [← eq]; exact base
  have a := (lt_next R).mp l
  have hit (u) (v : u ≤ t) : remaining.sees R u t := by
    simp [Scan.sees,remaining,R.left_pair,R.right_pair,v]
  rw [remaining.step,remaining.step,if_pos (hit j a),if_pos (hit i (lt.le.trans a)),lt_next,next]
  exact ih a
end
end R5WPool
