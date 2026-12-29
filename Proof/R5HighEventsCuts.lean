import R5HighEventsStage
import R5HighEmbed

/-! 零价在第一表支付。其余实价的右切都有紧邻的左切，允许表中有空格。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5HighEvents.Grid
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open HeadClock HeadClock.OldDef R5WDescent R5HighPay
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} (G : Grid K n B)

def actual (live : Price B.H (n+1) K → Prop) : Grid K n B :=
  ⟨R5HighEmbed.encode B K,R5HighEmbed.strict B K,live⟩

theorem blank_lt (i : Num B.V) (b : Bool) : G.slot (toLex (.inl i)) b < G.mid.val := by
  apply Prod.Lex.lt_iff.mpr
  left; change (1 : Fin (n+6)).val < (2 : Fin (n+6)).val; rw [two_val,Fin.val_one]; decide

theorem high_gt (p : Price B.H (n+1) K) (b : Bool) : G.mid.val < G.slot (toLex (.inr p)) b := by
  apply Prod.Lex.lt_iff.mpr
  left; change (2 : Fin (n+6)).val < (ofLex p).1.val+3; rw [two_val]; omega

theorem adjacent {q : Fee K n B} (a : G.active q) :
    G.cut a false < G.cut a true ∧ ∀ u, u < G.cut a true → u ≤ G.cut a false := by
  letI := numOrder B.H
  refine ⟨G.slot_lt.mpr (.inr ⟨rfl,by decide⟩),?_⟩
  intro u l
  rcases G.casesE u with rfl|rfl|rfl|⟨r,b,h,rfl⟩
  · exact (G.bounds _).1
  · obtain ⟨i|p,rfl⟩ := toLex.surjective q
    · exact ((G.blank_lt i true).not_gt l).elim
    exact (G.high_gt p false).le
  · exact ((G.bounds _).2.not_gt l).elim
  rcases G.slot_lt.mp l with k|⟨rfl,k⟩
  · exact ((G.slot_lt (b:=b) (c:=false)).mpr (.inl k)).le
  cases b
  · exact le_rfl
  exact (lt_irrefl _ k).elim

open Classical in
def bill (q : Fee K n B) : Stage K n B :=
  if q = free K n B then G.first.val else G.slot q true

theorem bill_free : G.bill (free K n B) = G.first.val := by simp [bill]

theorem active_ne {q : Fee K n B} (a : G.active q) : q ≠ free K n B := by
  rintro rfl
  exact a rfl

theorem bill_active {q : Fee K n B} (a : G.active q) : G.bill q = (G.cut a true).val := by
  rw [bill,if_neg (G.active_ne a)]; rfl

theorem free_le (q : Fee K n B) : letI := numOrder B.H; free K n B ≤ q := by
  letI := numOrder B.H
  obtain ⟨i|p,rfl⟩ := toLex.surjective q
  · exact le_of_not_gt fun l => (BareNumbers.numbers B.H).zero_min i (Sum.Lex.inl_lt_inl_iff.mp l)
  exact (Sum.Lex.inl_lt_inr _ p).le

theorem bill_strict : letI := numOrder B.H; StrictMono G.bill := by
  letI := numOrder B.H
  intro q r l
  have h := (free_le q).trans_lt l
  rw [bill,bill,if_neg h.ne']
  split
  · exact (G.slot_bounds _ _).1
  exact G.slot_lt.mpr (.inl l)

theorem left_iff {q : Fee K n B} (a : G.active q) (r : Fee K n B) : letI := numOrder B.H
    G.bill r ≤ (G.cut a false).val ↔ r < q := by
  letI := numOrder B.H
  constructor
  · intro l
    apply G.bill_strict.lt_iff_lt.mp
    rw [G.bill_active a]
    exact l.trans_lt (G.adjacent a).1
  intro l
  unfold bill
  split
  · exact (G.bounds _).1
  exact ((G.slot_lt (b:=true) (c:=false)).mpr (.inl l)).le

theorem right_iff {q : Fee K n B} (a : G.active q) (r : Fee K n B) : letI := numOrder B.H
    G.bill r ≤ (G.cut a true).val ↔ r ≤ q := by
  letI := numOrder B.H
  rw [← G.bill_active a,G.bill_strict.le_iff_le]

end
end R5HighEvents.Grid
