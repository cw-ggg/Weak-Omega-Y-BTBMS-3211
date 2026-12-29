import R5HighCheapBand

/-! 首差比较在段内保留原字即可。计数只读出首个低于顶字的归约位置。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace R5HighCheap
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighLevels R5HighUp
open R5WFreeze R5WKeys R5WChanges R5WInternal R5WPool R5WPrices Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
local infixr:67 " ::: " => Hist.cons
variable {B : Base} {K n r : ℕ} {z : Obj B} {I : Oracle K r B}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] (e : R5HighUp.Entry B.H K n z) {C : Type} [LinearOrder C]
  (trim : Trim e.order (pureZero e.sound e.X.names) C)
local notation "M" => (World.mk B K n z e)
local notation "T" => R5HighPrice.physicalTable e.sound e.complete e.X.names trim K n

theorem start_eval (h : Fin (n+2)) (x : Obj B) (k : Num B.V) (v : Env B) :
    (start K r h).eval I (num B k ::: x ::: v) ↔ (T).start x k K = (T).numeral h.val := by
  refine ((oneRead K h.val K r).choose_spec M I (k,x,v)).trans ?_
  dsimp only
  rw [origin_eq e trim]
  rfl

theorem band_eq (d : ℕ) (x : Obj B) (k s : Num B.V) :
    band K d M x k s = mask trim.alpha d ((T).full x k (add e.R ((T).start x k d) s)) := by
  unfold band physical position
  rw [low_eq e trim,origin_eq e trim]
  change @ite (WithBot e.A) (trim.alpha.lo d ≤ (T).full x k (add e.R ((T).start x k d) s)) (Classical.propDecidable _)
    (↑(e.split.height x (R5WPrices.index e.R (decoderFor (K+1)) B.H x (e.R.S k)
      (add e.R ((T).start x k d) s))) : WithBot e.A) ⊥ = _
  unfold mask R5HighPrice.Table.full
  rw [form]
  split <;> simp [Alphabet.lo]

variable {Y : R5WChart.Rows B.H} (u : R5HighPrice.Actual (R5HighPrice.physicalTable e.sound e.complete e.X.names trim K n) Y)
include u

theorem sheet_eval (h : Fin (n+2)) (p : Y.Occ) (v : Env B) :
    (start K r h).eval I (num B p.val.2 ::: p.val.1 ::: v) ↔
      (T).sheet p.val.1 p.val.2 = h := by
  rw [start_eval e trim,← (u.row p).sheet_eq (u.length p), (T).numStrict.injective.eq_iff]
  exact Fin.ext_iff.symm

theorem after_start (d : ℕ) (p : Y.Occ) (s : Num B.V) :
    (T).full p.val.1 p.val.2 (add e.R ((T).start p.val.1 p.val.2 d) s) < trim.alpha.lo (d+1) := by
  apply lt_of_not_ge
  rw [← (u.row p).start (u.length p) d]
  have zero : add e.R ((T).start p.val.1 p.val.2 d) e.R.zero = (T).start p.val.1 p.val.2 d :=
    (PA.numbers e.R.toRaw).add_zero _
  exact (zero.symm.trans_le ((R5WBlocks.shift_strict e.R _).monotone (R5WBlocks.zero_le e.R s))).not_gt

theorem band_lt (j : Fin (K+1)) (p q : Y.Occ) (s : Num B.V) :
    band K (K-j.val) M p.val.1 p.val.2 s < band K (K-j.val) M q.val.1 q.val.2 s ↔
      u.audit.tails p j.succ s < u.audit.tails q j.succ s := by
  rw [band_eq e trim,band_eq e trim,u.tails,u.tails]
  exact mask_lt (K-j.val) trim.alpha (after_start e trim u _ p s) (after_start e trim u _ q s)

theorem earlier_eval (j : Fin (K+1)) (p q : Y.Occ) (v : Env B) :
    (earlier K r j).eval I (num B p.val.2 ::: p.val.1 ::: num B q.val.2 ::: q.val.1 ::: v) ↔
      Diff (u.audit.tails p j.succ) (u.audit.tails q j.succ) := by
  refine ((twoRead K (K-j.val) K r).choose_spec M I (p.val.2,p.val.1,q.val.2,q.val.1,v)).trans ?_
  refine exists_congr fun i => and_congr (forall_congr' fun s => imp_congr_right fun _ => ?_)
    (band_lt e trim u j p q i)
  dsimp only
  rw [eq_iff_le_not_lt,← not_lt,eq_iff_le_not_lt,← not_lt,
    band_lt e trim u j p q s,band_lt e trim u j q p s]

end
end R5HighCheap
