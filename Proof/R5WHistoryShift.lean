import R5WHistoryOld

/-! Verify the coordinate shift used by the two-cursor scan. Both kinds
of snoc nodes are checked at every smaller code, including zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WHistory
open R5WInternal R5WCode Encodable Denumerable OneY.PairPTO.ACA TBMS.Native
open Primrec (fst snd const)
noncomputable section

def diff : Raw.Func := compute (fun z => z.unpair.1 - z.unpair.2)
  (Primrec.nat_sub.comp (fst.comp Primrec.unpair) (snd.comp Primrec.unpair))

def moving : Raw.Func := compute (fun z => encode (raisedPair z.unpair.1.unpair z.unpair.2))
  (Primrec.encode.comp (pr_raisedPair.comp (Primrec.unpair.comp (fst.comp Primrec.unpair))
    (snd.comp Primrec.unpair)))

theorem diff_pr : Raw.PR diff := compute_pr _ _
theorem moving_pr : Raw.PR moving := compute_pr _ _

variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {f g h : Raw.Func}

def move (r d x : N) := moving R (R.pair (R.pair r d) x)

def Shift (r d x : N) :=
  let m := move R r d
  let p := pred R x
  let u := R.left p
  let v := R.right p
  let w := R.left (R.right (m x) |> pred R |> R.right)
  (x = R.zero ∧ m x = R.pair R.zero R.zero) ∨
  (x = R.S p ∧ u < x ∧ v < x ∧ R.right v < x ∧
    R.left (m x) = R.S (R.pair (R.left (m u)) (R.right (m v))) ∧
    R.right (m x) = R.S (R.pair (R.right (m u)) (R.pair w (R.left (m (R.right v))))) ∧
    (R.left v < r → w = R.left v) ∧ (¬ R.left v < r → w = add R (R.left v) d))

theorem move_pr (r : Raw.PR f) (d : Raw.PR g) (x : Raw.PR h) :
    Raw.PR (fun A z => move A (f A z) (g A z) (h A z)) := moving_pr.comp ((r.pair d).pair x)

theorem shift_pr (r : Raw.PR f) (d : Raw.PR g) (x : Raw.PR h) :
    Raw.PRPred (fun A z => Shift A (f A z) (g A z) (h A z)) := by
  have m := move_pr r d x
  have p := pred_pr.comp x
  have u := p.left
  have v := p.right
  have a := move_pr r d u
  have b := move_pr r d v
  have c := move_pr r d v.right
  have w := (pred_pr.comp m.right).right.left
  have z := Raw.PR.zero
  have bump := ((v.left.lt r).imp (w.eq v.left)).and ((v.left.lt r).neg.imp (w.eq (add_pr v.left d)))
  have e := m.left.eq (a.left.pair b.right).succ
  have q := m.right.eq (a.right.pair (w.pair c.left)).succ
  exact ((x.eq z).and (m.eq (z.pair z))).or ((x.eq p.succ).and ((u.lt x).and ((v.lt x).and
    ((v.right.lt x).and (e.and (q.and bump))))))

theorem move_std (r d x : Nat) : move StdM r d x = encode (raisedPair (r,d) x) := by
  rw [move,moving,compute_std,show StdM.pair = Nat.pair from rfl,Nat.unpair_pair,Nat.unpair_pair]

theorem shift_std (r d x : Nat) : Shift StdM r d x := by
  cases x with
  | zero =>
    left
    refine ⟨rfl,?_⟩
    rw [move_std,raisedPair,show (0 : Nat) = encode Expr.nil from rfl,ofNat_encode]
    rw [show encode Expr.nil = encode Column.nil from rfl,ofNat_encode,TBMSY.BTBMS.NER.Raw.raise,TBMSY.BTBMS.NER.Raw.raiseColumn]
    rfl
  | succ p =>
    obtain ⟨u,v,rfl⟩ : ∃ u v, Nat.pair u v = p := ⟨_,_,Nat.pair_unpair p⟩
    obtain ⟨v,h,rfl⟩ : ∃ v' h, Nat.pair v' h = v := ⟨_,_,Nat.pair_unpair v⟩
    let t := Nat.pair v h
    let x := Nat.pair u t + 1
    have e : ofNat Expr x = (ofNat Expr u).snoc (ofNat Column t) := by
      rw [← ofNat_encode ((ofNat Expr u).snoc (ofNat Column t))]
      apply congrArg (ofNat Expr)
      change x = Nat.pair (encode (ofNat Expr u)) (encode (ofNat Column t)) + 1
      rw [encode_ofNat,encode_ofNat]
    have c : ofNat Column x = (ofNat Column u).snoc v (ofNat Expr h) := by
      rw [← ofNat_encode ((ofNat Column u).snoc v (ofNat Expr h))]
      apply congrArg (ofNat Column)
      change x = Nat.pair (encode (ofNat Column u)) (Nat.pair v (encode (ofNat Expr h))) + 1
      rw [encode_ofNat,encode_ofNat]
    have pre : pred StdM x = StdM.pair u t := pred_std _
    change Shift StdM r d x
    right
    have ht := Nat.lt_succ_of_le (Nat.right_le_pair u t)
    rw [pre,StdM.left_pair,StdM.right_pair,show StdM.right t = h from StdM.right_pair v h]
    refine ⟨rfl,Nat.lt_succ_of_le (Nat.left_le_pair _ _),ht,(Nat.right_le_pair _ _).trans_lt ht,?_⟩
    simp only [move_std,raisedPair,e,c,TBMSY.BTBMS.NER.Raw.raise,TBMSY.BTBMS.NER.Raw.raiseColumn]
    have pack (a : Expr) (b : Column) : encode (a,b) = StdM.pair (encode a) (encode b) := rfl
    have snoc (a : Column) (v : Nat) (b : Expr) : encode (a.snoc v b) =
      StdM.S (StdM.pair (encode a) (StdM.pair v (encode b))) := rfl
    simp only [pack,snoc,StdM.left_pair,StdM.right_pair,pred_std,show StdM.left t = v from StdM.left_pair v h,
      add_std,TBMSY.BTBMS.NER.bump]
    exact ⟨rfl,trivial,fun l => if_pos l,fun l => if_neg l⟩
end
end R5WHistory
