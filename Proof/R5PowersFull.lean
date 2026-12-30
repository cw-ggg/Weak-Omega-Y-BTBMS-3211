import R5PowersCover
/-! 任一入口将覆盖初段推进至下一 ε 点，亦可消去区间内的主项。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Global.Layers.Powers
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
open Beyond (N)
variable {a : Ordinal.{0}} {i : Key}

theorem split (h : 0 < o) (c : ¬ IsPrincipal (· + ·) o) : ∃ a b : Ordinal.{0},
    0 < a ∧ IsPrincipal (· + ·) a ∧ a < o ∧ b < o ∧ b < a * ω ∧ a + b = o := by
  let a := ω ^ log ω o
  have d : 0 < a := opow_pos _ omega0_pos
  have p : IsPrincipal (· + ·) a := isPrincipal_add_omega0_opow _
  have l : a < o := (opow_log_le_self ω h.ne').lt_of_ne (fun e => c (e ▸ p))
  have j := Ordinal.add_sub_cancel_of_le l.le
  have w : o < a * ω := by unfold a;rw [← opow_succ];exact lt_opow_succ_log_self one_lt_omega0 _
  refine ⟨_,_,d,p,l,(Ordinal.sub_le_self _ _).lt_of_ne ?_,(Ordinal.sub_le_self _ _).trans_lt w,j⟩
  intro e
  rw [e] at j
  have y : a * ω ≤ o := by
    rw [← Ordinal.iSup_natCast,(isNormal_mul_right d).map_iSup bddAbove_of_small]
    apply Ordinal.iSup_le;intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.add_comm,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
      exact (isNormal_add_right a).monotone ih |>.trans_eq j
  exact w.not_ge y

theorem factor (m : AtKey i K a) (l : a ≤ o) (p : IsPrincipal (· + ·) o) :
    ∃ d : Ordinal.{0}, d ≤ log ω o ∧ a * ω ^ d = o := by
  obtain ⟨u,f,_⟩ := m.bounds
  have z := Ordinal.add_sub_cancel_of_le (log_mono_right ω l)
  refine ⟨log ω o - log ω a,Ordinal.sub_le_self _ _,?_⟩
  calc
    _ = ω ^ log ω a * ω ^ (log ω o - log ω a) := by rw [Power.logarithm u f]
    _ = o := by rw [← opow_add,z,Power.logarithm (u.trans_le l) p]

theorem AtKey.eliminate (m : AtKey i K a) (l : a ≤ o) (u : o < epsilonAbove a)
    (p : IsPrincipal (· + ·) o) (h : ∀ d, d < o → Covered K d) : Covered K o := by
  rcases l.eq_or_lt with rfl|l
  · exact m.cover
  obtain ⟨d,v,rfl⟩ := factor m l.le p
  have w := Power.logarithm (m.bounds.1.trans l) p
  have z := v.trans_lt ((log_le_self _ _).lt_of_ne (fun e => u.not_ge (epsilonAbove_le l (by rw [e] at w;exact w))))
  exact m.product (h _ z) (z.trans u)

theorem full (h : ∀ v, v < o → 0 < v → IsPrincipal (· + ·) v →
    (∀ d, d < v → Covered K d) → Covered K v) : Full K o := by
  intro v l
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases (show 0 ≤ v from zero_le).eq_or_lt with e|e
    · rw [← e];exact zero _
    by_cases c : IsPrincipal (· + ·) v
    · exact h v l e c (fun d f => ih d f (f.trans l))
    obtain ⟨a,b,d,p,u,w,j,r⟩ := split e c
    rw [← r];exact sum_left (ih a u (u.trans l)) d p (ih b w (w.trans l)) j

theorem AtKey.full_iff (m : AtKey i K a) : Full K (epsilonAbove a) ↔ Full K a := by
  refine ⟨fun h d l => h _ (l.trans (epsilonAbove_lt _)),fun h => full ?_⟩
  intro v l _ p ih
  rcases lt_or_ge v a with f|f
  · exact h _ f
  exact m.eliminate f l p ih

noncomputable abbrev E := epsilonAbove 1

theorem least (o : Ordinal.{0}) (f : ω ^ o = o) : E ≤ o := by
  have p : 0 < o := by rw [← f];exact opow_pos _ omega0_pos
  exact epsilonAbove_le ((one_lt_opow.mpr ⟨one_lt_omega0,p.ne'⟩).trans_eq f) f

theorem initial (K : ℕ) : Full K E := by
  rw [E,(at_one K).full_iff];intro o l;rw [Order.lt_one_iff.mp l];exact zero K

theorem local_power (m : AtKey i K a) (l : o < E) : Covered K (a * ω ^ o) :=
  m.product (initial K _ l) (l.trans_le (least _ (epsilonAbove_fixed _)))

theorem principal (m : AtKey i K a) (l : a ≤ o) (u : o < a * E) (c : IsPrincipal (· + ·) o) :
    Covered K o := by
  obtain ⟨d,_,rfl⟩ := factor m l c
  have b := (isNormal_mul_right m.bounds.1).strictMono.lt_iff_lt.mp u
  exact local_power m ((right_le_opow _ one_lt_omega0).trans_lt b)

theorem high_iff (h : a = M K ∨ a = N K) : Full (K+1) (epsilonAbove a) ↔ Full (K+1) a := by
  obtain ⟨_,m⟩ := at_high h;exact m.full_iff

def Skip (K : ℕ) (o : Ordinal.{0}) := ∃ i a, AtKey i K a ∧ a ≤ o ∧ o < epsilonAbove a

theorem full_iff : Full K o ↔ ∀ v, v < o → 0 < v → IsPrincipal (· + ·) v → ¬ Skip K v → Covered K v := by
  refine ⟨fun h v l _ _ _ => h v l,fun h => full ?_⟩
  intro v l z c ih
  by_cases b : Skip K v
  · obtain ⟨_,_,m,r,u⟩ := b;exact m.eliminate r u c ih
  exact h v l z c b

end R5Global.Layers.Powers
