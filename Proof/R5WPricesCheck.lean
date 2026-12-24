import R5WPricesCatalogue
import R5WKeys

/-! Local numerical checks shared by all the tapes at one root. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WPrices
open R5WInternal R5WCode R5WKeys R5KProgram TBMS.Native Encodable Denumerable OneY.PairPTO.ACA
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
  {m : ℕ} (D : Decoder m) {f g : Raw.Func}

abbrev gap (x y : N) := R5WHistory.diff R (R.pair x y)

def extend (x r : N) :=
  let a := R.pair (R.S r) R.zero
  R.S (R.pair x (R.S (R.pair (R.S (R.pair R.zero a)) a)))

abbrev tapeCap (r : N) (j : Nat) := expr R (cap R r j)

def Appends (x r : N) :=
  let w := expr R x
  let u := expr R (extend R x r)
  let k := len R w
  let s := R.S
  let a := R.pair (s R.one) (s r)
  let b := R.pair R.zero R.zero
  len R u = s (s (s (s (s (s k))))) ∧ Agree R u w k ∧
  get R u k = R.pair R.one R.zero ∧ get R u (s k) = a ∧ get R u (s (s k)) = b ∧
  get R u (s (s (s k))) = a ∧ get R u (s (s (s (s k)))) = b ∧ get R u (s (s (s (s (s k))))) = b

theorem appends_pr (x : Raw.PR f) (r : Raw.PR g) :
    Raw.PRPred (fun A z => Appends A (f A z) (g A z)) := by
  have e : Raw.PR expr := compute_pr _ _
  have d := r.succ.pair Raw.PR.zero
  have u := e.comp (x.pair (((Raw.PR.zero.pair d).succ.pair d).succ)).succ
  have w := e.comp x
  have k := len_pr w
  have b := Raw.PR.zero.pair Raw.PR.zero
  have a := Raw.PR.zero.succ.succ.pair r.succ
  exact ((len_pr u).eq k.succ.succ.succ.succ.succ.succ).and ((agree_pr u w k).and
    (((get_pr u k).eq (Raw.PR.zero.succ.pair Raw.PR.zero)).and (((get_pr u k.succ).eq a).and
    (((get_pr u k.succ.succ).eq b).and (((get_pr u k.succ.succ.succ).eq a).and
    (((get_pr u k.succ.succ.succ.succ).eq b).and ((get_pr u k.succ.succ.succ.succ.succ).eq b)))))))

theorem appended (x r : Nat) : traverse (ofNat Expr (extend StdM x r)) = traverse (ofNat Expr x) ++ double r := by
  have h : extend StdM x r = encode ((ofNat Expr x).snoc (R4Validity.col (R5WColors.pair r))) := by
    simp only [R4Validity.col,R5WColors.pair,List.map_cons,R4Validity.cell,R4Validity.enc_empty]
    change _ = Nat.pair (encode (ofNat Expr x)) _ + 1
    rw [encode_ofNat];rfl
  rw [h,ofNat_encode,traverse_eq,Expr.columns,List.flatMap_append,← traverse_eq]
  have e : R5WKeys.traverse Expr.nil = [] := by rw [traverse_eq];rfl
  simp only [List.flatMap_cons,List.flatMap_nil,tape,R4Validity.entries,R5WColors.pair,List.map_cons,List.map_nil,
    R4Validity.cell,R4Validity.enc_empty,List.cons_append,List.nil_append,e]
  rfl

theorem appends_std (x r : Nat) : Appends StdM x r := by
  simp only [Appends,expr,compute_std,appended,Agree,len_std,get_std,spool_cells,List.length_map,
    List.map_append,List.length_append,List.getD_eq_getElem?_getD,show StdM.S = Nat.succ from rfl]
  let l := (traverse (ofNat Expr x)).map encode
  have e : l.length = (traverse (ofNat Expr x)).length := List.length_map _
  refine ⟨rfl,fun i h => ?_,?_⟩
  · rw [List.getElem?_append_left (e.symm ▸ h)]
  simp only [← e]
  have t (i : Nat) : (l ++ (double r).map encode)[l.length + i]? = ((double r).map encode)[i]? := by
    rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  generalize h : (traverse (ofNat Expr x)).map encode = L
  change l = L at h
  subst L
  have w (i : Nat) := congrArg (fun a : Option Nat => a.getD 0) (t i)
  exact ⟨w 0,w 1,w 2,w 3,w 4,w 5⟩

def Rule (x y : N) := Appends R x y ∧ gap R (R.S x) x = R.one ∧
  (y < x → add R y (gap R x y) = x) ∧
  (W (indexOf D.compare.program) x y ∨ x = y ∨ W (indexOf D.compare.program) y x)

theorem rule_pr : R5WInternal.Reads (fun B => Rule B D) := by
  intro _ _ a b
  exact (appends_pr a b).and (((R5WHistory.diff_pr.comp (a.succ.pair a)).eq Raw.PR.zero.succ).and
    (((b.lt a).imp ((add_pr b (R5WHistory.diff_pr.comp (a.pair b))).eq a)).and
    ((call_pr _ D.compare.bounded a b).or ((a.eq b).or (call_pr _ D.compare.bounded b a)))))

theorem rule_std (x y : Nat) : Rule StdM D x y := by
  refine ⟨appends_std _ _,?_,?_,?_⟩
  · rw [gap,R5WHistory.diff_std];exact Nat.add_sub_cancel_left x 1
  · intro h;rw [gap,R5WHistory.diff_std,add_std,Nat.add_sub_of_le h.le]
  rw [D.compare.std,D.compare.std]
  cases e : TBMS.Native.cmp (ofNat Expr x) (ofNat Expr y) with
  | lt => exact .inl e
  | gt => exact .inr (.inr (by rw [precedes,ExprLt,cmp_swap,e];rfl))
  | eq => exact .inr (.inl (by simpa only [encode_ofNat] using congrArg encode ((cmp_eq_iff _ _).mp e)))

def guard (u : N) := ∀ z ≤ u, Rule R D (R.left z) (R.right z)

theorem guard_pr : Raw.PRPred (fun B u => guard B D u) := by
  refine ((rule_pr D Raw.PR.id.right.left Raw.PR.id.right.right).allBound Raw.PR.id.succ).of_iff ?_
  intro M _ _ V B z
  simp only [guard,B.right_pair,B.s,B.M.lt_next_iff]

def extra : R5WHistory.Extra m where
  check B := guard B D
  pr := guard_pr D
  std _ _ _ _ := rule_std D _ _

theorem congruent {E : Decoder m} (e : E.compare = D.compare) (x : N) :
    (extra E).check R x ↔ (extra D).check R x := by simp only [extra,guard,Rule,e]

open OmegaY.PTO.Gap Thin Reduct HeadClock R5WDescent OneY.PairPTO.ACA.Second
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} [LinearOrder (Num V)] [Zero (Num V)]
  (M : RawModel (Tests V)) {d : Num V → Num V}

structure Sound (R : RawModel W) (D : Decoder m) : Prop where
  base : R5WKeys.Sound R D
  check : ∀ x y, Rule R D x y

theorem sound (names : BareRun.Named H) (ad : Admissible H (OldInduction.old H ∘ d))
    (fall : ∀ i j, i < j → Earlier M (d j) (d i)) (base : R5WKeys.Checked M D)
    (ok : ∀ n, (extra D).check M (d n)) : Sound M D := by
  refine ⟨base.sound,fun x y => ?_⟩
  obtain ⟨n,l⟩ := R5WMixedRows.unbounded M names ad fall (M.pair x y)
  have q := ok n _ l
  rw [M.left_pair,M.right_pair] at q
  exact q
end
end R5WPrices
