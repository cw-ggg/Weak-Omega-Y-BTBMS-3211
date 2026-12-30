import R5PowersEmbed
/-! 可判余类精确消去三个开区间。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Global.Layers.Powers.Global
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index unit pullB)
open R5Series.Figure.Gate.Fall (four raise powerB undoY unpower)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY massY massB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal OneY.PairPTO
open scoped Ordinal
open Beyond (Inner up strip Check)
variable {K : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
variable {o v : Ordinal.{0}}
open Higher (Hit M)
open Beyond (N extra)
def Remain (w : List ℕ) := Left w ∧ extra.toOrdinary w = none

def RemainB (f : Forest) := Right f ∧ extra.toWeak f = none

instance (w : List ℕ) : Decidable (Remain w) := by unfold Remain;infer_instance
instance (f : Forest) : Decidable (RemainB f) := by unfold RemainB;infer_instance

variable (g : Translation)
theorem combined : Total (run (g.merge extra)) ↔
    ∀ s : GeneratedExpr, Remain s.val.val → ∃ x, g.toOrdinary s.val.val = some x := by
  rw [total]
  constructor
  · intro h s c
    obtain ⟨x,e⟩ := h s c.1
    rw [Translation.merge_iff,c.2] at e;exact ⟨x,e.resolve_right (by simp)⟩
  intro h s c
  cases e : extra.toOrdinary s.val.val with
  | none =>
    obtain ⟨x,z⟩ := h s ⟨c,e⟩
    exact ⟨_,(Translation.merge_iff _ _ _ _).mpr (.inl z)⟩
  | some x => exact ⟨_,(Translation.merge_iff _ _ _ _).mpr (.inr e)⟩

theorem combinedB : Total (run (g.merge extra)) ↔
    ∀ x : Cut, RemainB x.val.val → ∃ s, g.toWeak x.val.val = some s := by
  rw [totalB]
  have b (f w) : (g.merge extra).toWeak f = some w ↔
      g.toWeak f = some w ∨ extra.toWeak f = some w := by
    rw [← Translation.inverse,Translation.merge_iff,g.inverse,extra.inverse]
  constructor
  · intro h x c
    obtain ⟨s,e⟩ := h x c.1
    rw [b,c.2] at e;exact ⟨s,e.resolve_right (by simp)⟩
  intro h x c
  cases e : extra.toWeak x.val.val with
  | none =>
    obtain ⟨w,z⟩ := h x ⟨c,e⟩
    exact ⟨_,(b _ _).mpr (.inl z)⟩
  | some w => exact ⟨_,(b _ _).mpr (.inr e)⟩


theorem remain_iff (e : rho s = R x) : Remain s.val.val ↔ RemainB x.val.val := by
  rw [Remain,RemainB,agree e]
  apply and_congr_right;intro _
  have u : EqualRank s.val.val x.val.val := ⟨_,_,rfl,rfl,e⟩
  constructor
  · intro h;by_contra n
    obtain ⟨v,m⟩ := Option.ne_none_iff_exists'.mp n
    have t := (extra.inverse _ _).mpr m
    have d := ((extra.sound t).identify u).mpr rfl
    rw [d,h] at t;contradiction
  intro h;by_contra n
  obtain ⟨v,m⟩ := Option.ne_none_iff_exists'.mp n
  have d := ((extra.sound m).identify u).mp rfl
  have t := (extra.inverse _ _).mp m;rw [d,h] at t;contradiction


theorem remain : Remain w ↔ Beyond.Remain w ∧ (Power.Can w → ∀ i, ¬ Span i (tag w) w) := by
  unfold Remain Left Beyond.Remain;tauto

theorem remainB : RemainB f ↔ Beyond.RemainB f ∧
    (Beyond.Visible f → ∀ i, ¬ SpanB i (tierB f) (unplace f)) := by
  unfold RemainB Right Beyond.RemainB;tauto

theorem span_index {i : Key} (h : AtKey i K o) (a : Window K s.val.val) (l : 0 < index s) :
    Span i K s.val.val ↔ o < index s ∧ index s < epsilonAbove o := by
  obtain ⟨v,y,k,d⟩ := Short.exists K l ((Level.bounded a).trans (Higher.aboveJ K))
  obtain ⟨b,m,_⟩ := Figure.Gate.Zero.slice d
  obtain rfl := identify b (Level.slice a) (m.trans k)
  exact (span_rank h d.1).trans (by rw [k])

theorem remaining (a : Window (K+1) s.val.val) : Remain s.val.val ↔ Beyond.Remain s.val.val ∧
    E ≤ index s ∧ (M K < index s → epsilonAbove (M K) ≤ index s) ∧
    (N K < index s → epsilonAbove (N K) ≤ index s) := by
  have d : Power.Can s.val.val := by unfold Power.Can tag;rw [Power.tier a];exact a
  rw [remain,imp_iff_right d,show tag s.val.val = K+1 from Power.tier a];apply and_congr_right;intro h
  have l := ((Beyond.remaining a).mp h).2.1.1
  have p := zero_lt_one.trans l
  have r := (span_index (at_one _) a p).not
  have u := (span_index (at_eight _) a p).not
  have v := (span_index (at_nine _) a p).not
  constructor
  · intro b
    exact ⟨le_of_not_gt (fun t => r.mp (b _) ⟨l,t⟩),fun m => le_of_not_gt (fun t => u.mp (b _) ⟨m,t⟩),
      fun n => le_of_not_gt (fun t => v.mp (b _) ⟨n,t⟩)⟩
  rintro ⟨b,m,n⟩ i
  cases i
  · exact r.mpr (fun t => b.not_gt t.2)
  · exact u.mpr (fun t => (m t.1).not_gt t.2)
  exact v.mpr (fun t => (n t.1).not_gt t.2)

theorem remainingB (a : Window (K+1) s.val.val) (e : rho s = R x) :
    RemainB x.val.val ↔ Beyond.RemainB x.val.val ∧ E ≤ index s ∧
    (M K < index s → epsilonAbove (M K) ≤ index s) ∧ (N K < index s → epsilonAbove (N K) ≤ index s) := by
  rw [← remain_iff e,remaining a,← Beyond.remain_iff e]

theorem reject (a : Window (K+1) s.val.val) (e : rho s = R x) (m : Remain s.val.val) :
    ¬ Hit sums (raw s x) := by
  intro h
  have t := necessary _ (p:=raw s x) ((graph _ _ _).mp h) m.1
  exact Beyond.reject a e ((remain.mp m).1) (Beyond.base _ t)

end R5Global.Layers.Powers.Global
