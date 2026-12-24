import R5WBlocksPool
import R5WHistorySeal

/-! At equal physical origins read the original codes directly. At different
origins raise both complete columns to their common sum, including heights. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WBlocks
open R5WInternal R5WCode OneY.PairPTO.ACA Geo Second Classical R5KProgram
open TBMS.Native Denumerable Encodable
open scoped R5WCode
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m) {f g t : Raw.Func}

def raised : Raw.Func := compute (fun z => encode (TBMSY.BTBMS.NER.Raw.raiseColumn 0
    z.unpair.1 (ofNat Column z.unpair.2))) (Primrec.encode.comp
      (pr_raiseColumn.comp ((Primrec.const 0).pair (Primrec.fst.comp Primrec.unpair))
        ((Primrec.ofNat Column).comp (Primrec.snd.comp Primrec.unpair))))

theorem raised_std (i c : Nat) : raised StdM (StdM.pair i c) =
    encode (TBMSY.BTBMS.NER.Raw.raiseColumn 0 i (ofNat Column c)) := by
  unfold raised
  rw [compute_std]
  simp only [show StdM.pair = Nat.pair from rfl,Nat.unpair_pair]

def active (z k : N) := Inside R (R.left z) (roots.countFn R z) (add R (R.right z) k)

def colAt (z k : N) := get R (R.left z) (add R (R.right z) k)

def up (z v k : N) := raised R (R.pair (R.right v) (colAt R z k))

def sameCol (z v k : N) :=
  (R.right z = R.right v ∧ colAt R z k = colAt R v k) ∨
  (R.right z ≠ R.right v ∧ up R z v k = up R v z k)

def EarlierCol (D : Decoder m) (a b : N) := a ≠ b ∧ First R (EntryLT R D) a b

def ltCol (z v k : N) :=
  (R.right z = R.right v ∧ EarlierCol R D (colAt R z k) (colAt R v k)) ∨
  (R.right z ≠ R.right v ∧ EarlierCol R D (up R z v k) (up R v z k))

def OuterLT (z v : N) := ∃ k < len R (R.left v), active R v k ∧
  (∀ i < k, active R v i → active R z i ∧ sameCol R z v i) ∧
  (¬ active R z k ∨ ltCol R D z v k)

theorem active_pr : R5WInternal.Reads (fun B => active B) := by
  intro _ _ a k
  have i := add_pr a.right k
  exact (i.lt (len_pr a.left)).and
    ((roots.count_pr.comp (a.left.pair i.succ)).eq (roots.count_pr.comp a).succ)

theorem col_pr (a : Raw.PR f) (k : Raw.PR g) :
    Raw.PR (fun B z => colAt B (f B z) (g B z)) :=
  get_pr a.left (add_pr a.right k)

theorem up_pr (a : Raw.PR f) (b : Raw.PR g) (k : Raw.PR t) :
    Raw.PR (fun B z => up B (f B z) (g B z) (t B z)) :=
  (show Raw.PR raised from compute_pr _ _).comp (b.right.pair (col_pr a k))

theorem earlier_pr : R5WInternal.Reads (fun B => EarlierCol B D) := by
  intro _ _ a b
  refine (a.eq b).neg.and (first_pr (r := fun B => EntryLT B D) ?_ a b)
  intro _ _ i j
  exact (i.left.lt j.left).or ((i.left.eq j.left).and (call_pr _ D.compare.bounded i.right j.right))

theorem outer_pr : R5WInternal.Reads (fun B => OuterLT B D) := by
  intro _ _ a b
  have z := a.comp Raw.PR.id.left
  have v := b.comp Raw.PR.id.left
  have k := Raw.PR.id.right
  have e := z.right.eq v.right
  have lt := (e.and (earlier_pr D (col_pr z k) (col_pr v k))).or
    (e.neg.and (earlier_pr D (up_pr z v k) (up_pr v z k)))
  have x := z.comp Raw.PR.id.left
  have y := v.comp Raw.PR.id.left
  have h := x.right.eq y.right
  have eq := (h.and ((col_pr x k).eq (col_pr y k))).or
    (h.neg.and ((up_pr x y k).eq (up_pr y x k)))
  have pre := ((active_pr y k).imp ((active_pr x k).and eq)).allBound k
  refine (((active_pr v k).and (pre.and ((active_pr z k).neg.or lt))).exBound
    (len_pr b.left)).of_iff ?_
  intro M _ _ Y B u
  simp only [OuterLT,sameCol,ltCol,B.left_pair,B.right_pair]

/-- The independent test compares all ordered pairs of empty roots. -/
def Decreasing (x : N) := ∀ i < len R x, ∀ j < len R x, i < j →
  roots.sees R x i → roots.sees R x j → ¬ OuterLT R D (R.pair x i) (R.pair x j)

theorem decreasing_pr : Raw.PRPred (fun B x => Decreasing B D x) := by
  have x := Raw.PR.id.left.left
  have i := Raw.PR.id.left.right
  have j := Raw.PR.id.right
  have l := (i.lt j).imp ((roots.test.pre (x.pair i)).imp ((roots.test.pre (x.pair j)).imp
    (outer_pr D (x.pair i) (x.pair j)).neg))
  refine ((l.allBound (len_pr Raw.PR.id.left)).allBound (len_pr Raw.PR.id)).of_iff ?_
  intro M _ _ Y B z
  simp only [Decreasing,Scan.sees,B.left_pair,B.right_pair]
end
end R5WBlocks
