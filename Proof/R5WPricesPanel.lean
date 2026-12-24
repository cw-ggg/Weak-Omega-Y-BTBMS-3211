import R5WPricesSchedule

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WPrices
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WChanges R5WChart Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A C K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : Nat} [LinearOrder A] [LinearOrder C] [LinearOrder K] {z : A}
  {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)] {L : ∀ i, R5WClock.LocalOrder H (G i)}
  {B : Rows H} {W : Groups B L} {p : ∀ i, R5WLogic.Prices (L i)}
  {D : R5WCode.Decoder n} {f : Old V → Num V → A} {r : Old V} {i : Num V}

theorem bare_word (h : Reads R D (col R H r) (f r) i) (b : ∀ t < i, f r t = z) :
    normal R D H f r i = bare z i := by
  have a (t) (l : t < i) : keep R D (col R H r) i t := by
    apply (h.iff_keep l).mpr
    intro u g _;rw [b _ g,b _ l]
  have eq : ∀ t ≤ i, count R D (col R H r) i t = t := by
    apply R5WBlocks.induction_num R ((R.M.idFn.le (R.M.K i)).imp
      (((maxima D).admitted R (R.pair (col R H r) i)).eq R.M.idFn))
    · intro; exact R5WBlocks.Scan.init ..
    intro t ih l
    have u := (R5WBlocks.next R).mp l
    rw [R5WBlocks.Scan.step,if_pos ((sees ..).mpr (a _ u)),ih u.le]
  funext t
  rw [bare]
  split
  · next l =>
    have v := at_keep R D (f r) l (a _ l)
    rw [eq t l.le,b _ l] at v; exact v
  next l =>
    rw [normal,word,dif_neg (by rw [eq _ le_rfl];exact l)]

namespace Paid
variable (a : Paid R W z) (p : ∀ i, R5WLogic.Prices (L i))
  {F : Five H (n+2)} {T : Event (W.source p) → Fibre H K S}
  (d : Panel R (W.scan F p) T A C) {e : Event (W.source p)}
  (full : ∀ x, a.full x = normal R D H f x.val.1 (R.S x.val.2))

include full in
theorem due (names : BareRun.Named H) (l : i < B.len r)
    (h : Reads R D (col R H r) (f r) (B.len r)) (b : ∀ t < B.clear r, f r t = z) :
    a.threshold p (W.due p r i) = normal R D H f r (R.S i) := by
  unfold Groups.due
  split
  · rw [a.right,full]
  next m =>
    have q : i < B.clear r := by
      refine lt_of_not_ge fun v => m ⟨?_,(R5WKeys.num_order names _ _ R.less).mpr l⟩
      exact (@not_lt _ (numOrder H) _ _).mp (mt (R5WKeys.num_order names _ _ R.less).mp v.not_gt)
    rw [a.bare_due names p]
    exact (bare_word (h.short ((R5WBlocks.next R).mpr l))
      (fun t u => b _ (((R5WBlocks.lt_next R).mp u).trans_lt q))).symm

def prices (e : Event (W.source p))
    (read : ∀ r, (T e).member r → Reads R D (col R H r) (f r) (B.len r))
    (bareAt : ∀ r, (T e).member r → ∀ t < B.clear r, f r t = z)
    (cell : ∀ r, (T e).member r → ∀ i, ∀ q : O H ×ₗ A, d.cell r i = ↑q → (ofLex q).2 = f r i)
    (edge : ∀ r, (T e).member r → ∀ q : O H ×ₗ A, d.cell r (B.len r) = ↑q →
      e ≤ middle _ ∧ z < (ofLex q).2)
    (eq : ∀ x, a.full x = normal R D H f x.val.1 (R.S x.val.2)) : R5WChanges.Prices d e where
  word := a.threshold p
  rise := a.rise d.names p
  outside := by
    intro g r h i l q t
    change B.len r = i at l
    subst i
    obtain ⟨u,y⟩ := edge r h q t
    have small (k : Num V) : bare z k R.zero < ↑(ofLex q).2 := by
      unfold bare; split
      · exact WithBot.coe_lt_coe.mpr y
      exact WithBot.bot_lt_coe _
    rcases g with rfl|⟨k,b,rfl⟩|⟨x,rfl⟩
    · rw [a.first_at]; exact small _
    · rw [a.empty_at]; exact small _
    exact (u.not_gt (by_row _ (by simp [row,paid,middle,site,R5WChart.single]))).elim
  advance := by
    intro r h i _ l q t
    change i < B.len r at l
    change ∃ w k, Push w (a.threshold p (W.due p r i)) _ k ∧ _
    rw [cell _ h i q t,a.due p eq d.names l (read r h) (bareAt _ h)]
    refine ⟨normal R D H f r i,_,((read _ h).short ((R5WBlocks.next R).mpr l)).push,?_,?_⟩
    · rintro rfl; exact zero_word ..
    rintro j rfl
    exact (a.due p eq d.names (((R5WBlocks.lt_next R).mpr le_rfl).trans l) (read _ h) (bareAt _ h)).symm
end Paid
end
end R5WPrices
