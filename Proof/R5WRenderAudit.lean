import R5WRenderNest
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WRender
open R5WInternal R5WCode TBMS.Native Encodable Denumerable OneY.PairPTO.ACA
open R5WKeys (column expr Token Tape spool spool_cells traverse traverse_eq tape)
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
  {m : ℕ} (D : Decoder m) {f g h a b : Raw.Func}
open R5WHistory (diff diff_pr diff_std Extra)
open R5KProgram

def Law (x y t : N) := Nest R x ∧ Core R D x ∧
    (W (indexOf D.compare.program) x y ∨ x = y ∨ W (indexOf D.compare.program) y x) ∧
    (t < x → x < y → diff R (R.pair x t) < diff R (R.pair y t))

theorem law_pr (p : Raw.PR f) (q : Raw.PR g) (r : Raw.PR h) :
    Raw.PRPred (fun A z => Law A D (f A z) (g A z) (h A z)) := by
  have e := (call_pr _ D.compare.bounded p q).or ((p.eq q).or (call_pr _ D.compare.bounded q p))
  exact (nest_pr p).and ((core_pr D p).and (e.and ((r.lt p).imp ((p.lt q).imp
    ((diff_pr.comp (p.pair r)).lt (diff_pr.comp (q.pair r)))))))

theorem law_std (x y t : ℕ) : Law StdM D x y t := by
  refine ⟨nest_std _,core_std D _,?_,by rw [diff_std,diff_std];omega⟩
  rw [D.compare.std,D.compare.std]
  unfold precedes ExprLt
  rw [cmp_swap (ofNat Expr x)]
  cases h : TBMS.Native.cmp (ofNat Expr x) (ofNat Expr y) with
  | eq => exact .inr (.inl (by simpa only [encode_ofNat] using congrArg encode ((cmp_eq_iff ..).mp h)))
  | lt => exact .inl rfl
  | gt => exact .inr (.inr rfl)

def guard (u : N) := ∀ z ≤ u, Law R D (R.left z) (R.left (R.right z)) (R.right (R.right z))

theorem guard_pr : Raw.PRPred (fun A u => guard A D u) := by
  have z := Raw.PR.id.right
  refine ((law_pr D z.left z.right.left z.right.right).allBound Raw.PR.id.succ).of_iff ?_
  intro M _ _ V B n
  simp only [guard,B.right_pair,B.s,B.M.lt_next_iff]

def audit : Extra m where
  check A := guard A D
  pr := guard_pr D
  std _ _ _ _ := law_std D _ _ _

def Laws := ∀ x y t, Law R D x y t

open OmegaY.PTO.Gap Thin Reduct HeadClock R5WDescent OneY.PairPTO.ACA.Second
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} [LinearOrder (Num V)] [Zero (Num V)]
  (M : RawModel (Tests V)) {d : Num V → Num V}

theorem laws (names : BareRun.Named H) (ad : Admissible H (OldInduction.old H ∘ d))
    (fall : ∀ i j, i < j → Earlier M (d j) (d i)) (ok : ∀ n, (audit D).check M (d n)) : Laws M D := by
  intro x y t
  obtain ⟨n,l⟩ := R5WMixedRows.unbounded M names ad fall (M.pair x (M.pair y t))
  have q := ok n _ l
  rw [M.left_pair,M.right_pair,M.left_pair,M.right_pair] at q
  exact q
end
end R5WRender
