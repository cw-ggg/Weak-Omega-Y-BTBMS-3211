import R5ELimitDouble
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Global.Layers.ELimit
open Eps
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index unit pullB)
open R5Series.Figure.Gate.Zero (Clean)
open R5Series.Figure.Gate.Fall (four raise powerB undoY unpower)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (massY massB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5PointAnchor (code bare duo)
open BTBMS (Forest)
open Ordinal
open OneY.PairPTO (epsilonAbove epsilonAbove_lt epsilonAbove_le epsilonAbove_fixed)
open scoped Ordinal
open Beyond (Inner strip Check)
open Powers (Basis Door)
variable {K n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
variable {a o v : Ordinal.{0}}

open Level (root)
open Higher (M)
open Beyond (N)

def chain (p : Data) (n : ℕ) := Nat.rec (motive:=fun _ => Data) p (fun _ => peak) n
noncomputable def level (a : Ordinal.{0}) (n : ℕ) := Nat.rec (motive:=fun _ => Ordinal.{0}) a (fun _ => ceilingE) n
noncomputable def roof (a : Ordinal.{0}) := ⨆ n, level a n

theorem lower (a : Ordinal.{0}) (n : ℕ) : level a n < roof a :=
  (gt (level a n)).trans_le (Ordinal.le_iSup (level a) (n+1))

theorem roofDouble (a : Ordinal.{0}) : Double (roof a) := by
  have u : (⨆ n, level a (n+1)) = roof a := by
    apply le_antisymm (Ordinal.iSup_le fun n => (lower a (n+1)).le)
    exact Ordinal.iSup_le fun n => (gt _).le.trans (Ordinal.le_iSup (fun n => level a (n+1)) n)
  have f : ω ^ roof a = roof a := by rw [← u];exact fixed_sup (fun n => (Eps.limit _).2.1)
  have l : ∀ b, b < roof a → ceilingE b < roof a := by
    intro b h
    obtain ⟨n,k⟩ := Ordinal.lt_iSup_iff.mp h
    exact (Eps.least (Eps.limit _) (k.trans (gt _))).trans_lt (lower a (n+1))
  exact ⟨⟨(Eps.limit a).1.trans (lower a 1),f,fun _ h => (Eps.strict _ 1).trans (l _ h)⟩,l⟩

theorem roofLeast (d : Double o) (l : a < o) : roof a ≤ o := by
  apply Ordinal.iSup_le;intro i;apply le_of_lt
  induction i with
  | zero => exact l
  | succ i ih => exact d.2 _ ih

theorem highStart (h : a = M K ∨ a = N K) : Start a := by
  have keyStart {i : Powers.Key} (m : Powers.AtKey i (K+1) a) (e : (Powers.key i (K+1)).1.getLast? ≠ some 4) : Start a := by
    obtain ⟨_,_,d,b,r,_⟩ := At.key m (limits h).2.1
    have l := (Eps.Global.keys i (K+1)).1
    rw [d] at e l
    rw [← r];exact (start b).mp ⟨l,e⟩
  rcases h with rfl|rfl
  · exact keyStart (Powers.at_eight _) (by change some (8 : ℕ) ≠ some 4;decide)
  exact keyStart (Powers.at_nine _) (by change some (9 : ℕ) ≠ some 4;decide)

namespace Global

theorem levels (m : Start a) (c : Covered K a) (l : a < root K) (n : ℕ) :
    Start (level a n) ∧ Covered K (level a n) ∧ level a n < root K := by
  induction n with
  | zero => exact ⟨m,c,l⟩
  | succ n ih => exact ⟨.inr (Eps.limit _),cover ih.1 ih.2.1 ih.2.2,(rootDouble _).2 _ ih.2.2⟩

theorem climb (c : Covered K a) (l : a < root K) : Full K (roof a) ↔ Full K a := by
  have b := (roofLeast (rootDouble _) l).trans_lt (ltJ _)
  refine ⟨fun f v j => f _ (j.trans (lower a 0)),fun f => (double_iff b.le).mpr ?_⟩
  intro v q d
  rcases lt_trichotomy v a with u|u|u
  · exact f _ u
  · rw [u];exact c
  exact (q.not_ge (roofLeast d u)).elim

theorem initial (K : ℕ) : Full K (roof 1) := by
  rw [climb (one _) (rootLimit _).1]
  intro v l;rw [Order.lt_one_iff.mp l];exact zero _

theorem runChain (u : At K p a) (m : Start a) (c : Covered K a) (l : a < root K) (n : ℕ) :
    At K (chain p n) (level a n) ∧ Higher.Success sums (Beyond.up K (chain p n)) := by
  have z : At K (chain p n) (level a n) := by
    induction n with
    | zero => exact u
    | succ n ih => exact (reached ih (levels m c l n).1 (levels m c l n).2.2).1
  refine ⟨z,?_⟩
  obtain ⟨_,_,e,b,r,_⟩ := z
  rw [e];exact pair _ (power _ ((match_iff b).mp (by rw [r];exact (levels m c l n).2.1)))

theorem high (h : a = M K ∨ a = N K) : Covered (K+1) (ceilingE a) :=
  cover (highStart h) (covered_old (Eps.Global.high h)) ((gt _).trans (limits h).2.2.1)

theorem highChain {i : Powers.Key} (h : a = M K ∨ a = N K) (z : Powers.AtKey i (K+1) a) (n : ℕ) :
    At (K+1) (chain (Powers.key i (K+1)) n) (level a n) ∧
    Higher.Success sums (Beyond.up (K+1) (chain (Powers.key i (K+1)) n)) :=
  runChain (At.key z (limits h).2.1) (highStart h) (covered_old (Eps.Global.high h)) ((gt _).trans (limits h).2.2.1) n

theorem firstChain (K n : ℕ) : At K (chain (unit K) n) (level 1 n) ∧
    Higher.Success sums (Beyond.up K (chain (unit K) n)) :=
  runChain (At.key (Powers.at_one _) (.inl rfl)) (.inl rfl) (one _) (rootLimit _).1 n

theorem repaired (h : a = M K ∨ a = N K) :
    ∃ s x, Window (K+1) s.val.val ∧ rho s = R x ∧ index s = ceilingE a ∧
      Eps.Global.Remain s.val.val ∧ Eps.Global.RemainB x.val.val ∧
      Eps.Global.sums.toOrdinary s.val.val = none ∧ Eps.Global.sums.toWeak x.val.val = none ∧
      Higher.Success sums (raw s x) := by
  obtain ⟨s,x,b,e,k,t,v,u,w⟩ := (Eps.Global.first_missing h).2
  exact ⟨s,x,b,e,k,t,v,u,w,success b e (by rw [k];exact high h)⟩

theorem proper : {p | Eps.Global.Domain Beyond.source p} ⊂ {p | Domain Beyond.source p} := by
  refine ⟨fun _ => extend,?_⟩
  obtain ⟨s,x,_,_,_,_,_,b,_,u⟩ := repaired (a:=M 0) (.inl rfl)
  intro h
  have a : Eps.Global.sums.toOrdinary s.val.val = some x.val.val :=
    (Eps.Global.graph _ _ _).mpr (h (show Domain Beyond.source (raw s x) from (graph _ _ _).mp u.1))
  rw [b] at a;contradiction

end Global
end R5Global.Layers.ELimit
