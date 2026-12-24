import R5WHistoryShift

/-! Equation at every pair of cursors for any cut of a visible row. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WHistory
open R5WInternal R5WCode Encodable Denumerable OneY.PairPTO.ACA TBMS.Native
open Primrec (fst snd const)
noncomputable section

abbrev Point := (Args × Nat) × Nat × Nat

def result (p : Point) :=
  let a := p.1.1
  let i := p.1.2
  let c := (ofNat Column ((cells a.1.1).getD i 0)).entries.drop p.2.1
  let q := ((ofNat Column a.2.1).entries.take a.2.2).drop p.2.2
  ((TBMSY.BTBMS.NER.Raw.retain (i+1) (a.1.2-i) c q).head?.getD (0,.nil)).1

theorem result_pr : Primrec result := by
  have a := fst.comp (@fst (Args × Nat) (Nat × Nat) _ _)
  have i := snd.comp (@fst (Args × Nat) (Nat × Nat) _ _)
  have col := pr_entries.comp (Primrec.ofNat Column)
  have c := (Primrec.list_getD 0).comp (cells_pr.comp (fst.comp (fst.comp a))) i
  have q := Primrec.list_take.comp (snd.comp (snd.comp a)) (col.comp (fst.comp (snd.comp a)))
  have d := Primrec.nat_sub.comp (snd.comp (fst.comp a)) i
  have src := Primrec.list_drop.comp (fst.comp snd) (col.comp c)
  have qry := Primrec.list_drop.comp (snd.comp snd) q
  have r := R5KProgram.pr_retain.comp (((Primrec.succ.comp i).pair d).pair (src.pair qry))
  exact fst.comp (Primrec.option_getD.comp (Primrec.list_head?.comp r) (const (0,Expr.nil)))

def cursor : Raw.Func := compute (fun z => result (ofNat Point z)) (result_pr.comp (Primrec.ofNat Point))

theorem cursor_pr : Raw.PR cursor := compute_pr _ _

variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m) {f g h l : Raw.Func}

def readAt (a i j k : N) := cursor R (R.pair (R.pair a i) (R.pair j k))

def Advance (a i j l : N) :=
  let s := get R (R.left (R.left a)) i
  let q := R.left (R.right a)
  let k := R.right (R.right a)
  let d := diff R (R.pair (R.right (R.left a)) i)
  let out := readAt R a i
  let h := R.right (get R s j)
  let u := R.left (move R (R.S i) d h)
  let v := R.right (get R q l)
  let lt := W (indexOf D.compare.program) u v
  (j = len R s → out j l = R.zero) ∧
  (l = k → Answer R s j (out j l)) ∧
  (j < len R s → l < k → (∀ w ≤ h, Shift R (R.S i) d w) ∧ Core R D u ∧ Core R D v ∧
    (lt → out j l = out (R.S j) l) ∧ (u = v → out j l = out (R.S j) (R.S l)) ∧
    (¬lt → u ≠ v → out j l = out j (R.S l)))

def Cursor (a i : N) :=
  let t := R.right (R.left a)
  let s := get R (R.left (R.left a)) i
  add R i (diff R (R.pair t i)) = t ∧ reply R a i = readAt R a i R.zero R.zero ∧
    ∀ j ≤ len R s, ∀ l ≤ R.right (R.right a), Advance R D a i j l

theorem readAt_pr (a : Raw.PR f) (i : Raw.PR g) (j : Raw.PR h) (k : Raw.PR l) :
    Raw.PR (fun A z => readAt A (f A z) (g A z) (h A z) (l A z)) :=
  cursor_pr.comp ((a.pair i).pair (j.pair k))

theorem advance_pr (a : Raw.PR f) (i : Raw.PR g) (j : Raw.PR h) (l' : Raw.PR l) :
    Raw.PRPred (fun A z => Advance A D (f A z) (g A z) (h A z) (l A z)) := by
  have s := get_pr a.left.left i
  have d := diff_pr.comp (a.left.right.pair i)
  have x := (get_pr s j).right
  have u := (move_pr i.succ d x).left
  have v := (get_pr a.right.left l').right
  have lt := call_pr _ D.compare.bounded u v
  have z := readAt_pr a i j l'
  have step := (lt.imp (z.eq (readAt_pr a i j.succ l'))).and
    (((u.eq v).imp (z.eq (readAt_pr a i j.succ l'.succ))).and
    (lt.neg.imp ((u.eq v).neg.imp (z.eq (readAt_pr a i j l'.succ)))))
  have w := Raw.PR.id.left
  have shift := (shift_pr (i.comp w).succ (d.comp w) Raw.PR.id.right).allBound x.succ
  have inner := (j.lt (len_pr s)).imp ((l'.lt a.right.right).imp
    (shift.and ((core_pr D u).and ((core_pr D v).and step))))
  refine (((j.eq (len_pr s)).imp (z.eq Raw.PR.zero)).and
    (((l'.eq a.right.right).imp (answer_pr s j z)).and inner)).of_iff ?_
  intro M _ _ V A n
  simp only [Advance,A.left_pair,A.right_pair,A.s,A.M.lt_next_iff]

theorem cursorTest_pr : R5WInternal.Reads (fun A => Cursor A D) := by
  intro f g a i
  have z := Raw.PR.zero
  have s := get_pr a.left.left i
  have p := Raw.PR.id.left
  have b := (advance_pr D (a.comp p.left) (i.comp p.left) p.right Raw.PR.id.right)
  have test := (b.allBound (a.comp p).right.right.succ).allBound (len_pr s).succ
  have sum := (add_pr i (diff_pr.comp (a.left.right.pair i))).eq a.left.right
  refine (sum.and (((respond_pr.comp (a.pair i)).eq (readAt_pr a i z z)).and test)).of_iff ?_
  intro M _ _ V A n
  simp only [Cursor,reply,A.left_pair,A.right_pair,A.s,A.M.lt_next_iff]
end
end R5WHistory
