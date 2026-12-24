import R5WInternalLex

/-! Local arithmetic checks for every occurrence including those under heights. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WInternal
open R5WCode TBMS.Native Encodable Denumerable OneY.PairPTO.ACA Second R5KProgram
open scoped R5WCode
noncomputable section

variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m) {f g t : Raw.Func}

def Core (u : N) := ∀ x ≤ u, ArrayOK R x ∧ ∀ y ≤ u,
  (W (indexOf D.compare.program) x y ↔ WordLT R D x y)

theorem core_pr (a : Raw.PR f) : Raw.PRPred (fun A z => Core A D (f A z)) := by
  have x := Raw.PR.id.left.right
  have y := Raw.PR.id.right
  have cmp := (call_pr _ D.compare.bounded x y).iff (word_pr D x y)
  refine (((array_pr.pre y).and (cmp.allBound (a.comp Raw.PR.id.left).succ)).allBound a.succ).of_iff ?_
  intro N _ _ W A z
  simp only [Core,A.left_pair,A.right_pair,A.s,A.M.lt_next_iff]

theorem core_std (x : Nat) : Core StdM D x := fun a _ =>
  ⟨array_std a,fun b _ => (D.compare.std a b).trans (word_std D a b).symm⟩

def add := (PA.numbers R.toRaw).plus

theorem add_pr (a : Raw.PR f) (b : Raw.PR g) : Raw.PR (fun A z => add A (f A z) (g A z)) := by
  obtain ⟨c,hc,k⟩ := a.pair b
  exact ⟨.comp PA.add c,⟨PA.add_pr,hc⟩,fun A z =>
    (A.comp_eval (k A z)).mpr ((PA.numbers A.toRaw).add_eval _ _)⟩

def cap (r : N) : Nat → N :=
  let a := R.pair (R.S r) R.zero
  let c := R.S (R.pair (R.S (R.pair R.zero a)) a)
  Nat.rec R.zero (fun _ p => R.S (R.pair p c))

theorem cap_succ (r : N) (n : Nat) : cap R r (n+1) =
    let a := R.pair (R.S r) R.zero
    let c := R.S (R.pair (R.S (R.pair R.zero a)) a)
    R.S (R.pair (cap R r n) c) := rfl

theorem cap_pr (n : Nat) (a : Raw.PR f) : Raw.PR (fun A z => cap A (f A z) n) := by
  induction n with
  | zero => exact Raw.PR.zero
  | succ n ih =>
    have e := a.succ.pair Raw.PR.zero
    exact (ih.pair (((Raw.PR.zero.pair e).succ.pair e).succ)).succ

def good (m b x : Nat) :=
  ((rows (ofNat Expr x)).all fun p => rowOK m (b+p.1,p.2)) = true

theorem test (m : Nat) : Nonempty (BitTest (good m)) := by
  apply bitTest
  apply Primrec.eq.comp _ (Primrec.const true)
  apply pr_all (pr_rows.comp ((Primrec.ofNat Expr).comp Primrec.snd))
  exact .mk ((pr_rowOK m).comp ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)))

variable (T : BitTest (good m))

/-- The extra sum bound allows the same finite test to apply at the new base. -/
def At (u b x : N) := b ≤ u ∧ x ≤ u ∧ add R b x ≤ u ∧ W (indexOf T.program) b x

def Inner (r h : N) := ∀ i < len R h, R.zero < len R (get R h i) ∧
  r < R.left (get R (get R h i) R.zero)

def Slot (u r e : N) := R.zero < R.left e ∧ R.left e ≤ r ∧ Inner R r (R.right e) ∧
  Core R D (cap R r (m+1)) ∧ W (indexOf D.compare.program) (R.right e) (cap R r (m+1)) ∧
  At R T u (R.S r) (R.right e)

def Row (u r c : N) := ∀ j < len R c, Slot R D T u r (get R c j) ∧
  (R.S j < len R c → ¬EntryLT R D (get R c j) (get R c (R.S j)))

def Laws (u : N) := ∀ b ≤ u, ∀ x ≤ u, At R T u b x →
  ∀ i < len R x, Row R D T u (add R b i) (get R x i)

def Audit (u : N) := Core R D u ∧ At R T u R.zero u ∧ Laws R D T u

theorem at_pr (a : Raw.PR t) (b : Raw.PR f) (x : Raw.PR g) :
    Raw.PRPred (fun A z => At A T (t A z) (f A z) (g A z)) := by
  refine ((a.lt b).neg.and ((a.lt x).neg.and (((a.lt (add_pr b x)).neg).and
    (call_pr _ T.bounded b x)))).of_iff ?_
  intro N _ _ W A z
  simp only [At,not_lt]

theorem inner_pr : Reads (fun A => Inner A) := by
  intro f g a b
  have c := get_pr (b.comp Raw.PR.id.left) Raw.PR.id.right
  refine (((Raw.PR.zero.lt (len_pr c)).and
    ((a.comp Raw.PR.id.left).lt (get_pr c Raw.PR.zero).left)).allBound (len_pr b)).of_iff ?_
  intro N _ _ W A z
  simp only [Inner,A.left_pair,A.right_pair]

theorem slot_pr (a : Raw.PR t) (r : Raw.PR f) (e : Raw.PR g) :
    Raw.PRPred (fun A z => Slot A D T (t A z) (f A z) (g A z)) := by
  have c := cap_pr (m+1) r
  refine ((Raw.PR.zero.lt e.left).and ((r.lt e.left).neg.and ((inner_pr r e.right).and
    ((core_pr D c).and ((call_pr _ D.compare.bounded e.right c).and
    (at_pr T a r.succ e.right)))))).of_iff ?_
  intro N _ _ W A z
  simp only [Slot,not_lt]

theorem row_pr (a : Raw.PR t) (r : Raw.PR f) (c : Raw.PR g) :
    Raw.PRPred (fun A z => Row A D T (t A z) (f A z) (g A z)) := by
  have s := c.comp Raw.PR.id.left
  have i := Raw.PR.id.right
  have e := get_pr s i
  have v := get_pr s i.succ
  have lt := (e.left.lt v.left).or ((e.left.eq v.left).and
    (call_pr _ D.compare.bounded e.right v.right))
  have l := slot_pr D T (a.comp Raw.PR.id.left) (r.comp Raw.PR.id.left) e
  refine ((l.and ((i.succ.lt (len_pr s)).imp lt.neg)).allBound (len_pr c)).of_iff ?_
  intro N _ _ W A z
  simp only [Row,EntryLT,A.left_pair,A.right_pair]

theorem laws_pr : Raw.PRPred (fun A z => Laws A D T z) := by
  have u := Raw.PR.id.left.left
  have b := Raw.PR.id.left.right
  have x := Raw.PR.id.right
  have line := row_pr D T Raw.PR.id.left.left.left (add_pr Raw.PR.id.left.left.right x)
    (get_pr Raw.PR.id.left.right x)
  have law := (at_pr T u b x).imp (line.allBound (len_pr x))
  refine ((law.allBound Raw.PR.id.left.succ).allBound Raw.PR.id.succ).of_iff ?_
  intro N _ _ W A z
  simp only [Laws,A.left_pair,A.right_pair,A.s,A.M.lt_next_iff]

theorem audit_pr : Raw.PRPred (fun A z => Audit A D T z) :=
  (core_pr D Raw.PR.id).and ((at_pr T Raw.PR.id Raw.PR.zero Raw.PR.id).and (laws_pr D T))
end
end R5WInternal
