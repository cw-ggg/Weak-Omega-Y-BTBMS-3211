import R5EpsCover
/-! 最小的严格更大 ε 极限和它的可执行有限逼近。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Global.Layers.Eps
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

noncomputable def stage (a : Ordinal.{0}) (n : ℕ) : Ordinal.{0} :=
  Nat.rec (motive:=fun _ => Ordinal.{0}) a (fun _ => epsilonAbove) n

noncomputable def ceilingE (a : Ordinal.{0}) := ⨆ n, stage a n

def tower (p : Data) (n : ℕ) := Nat.rec (motive:=fun _ => Data) p (fun _ => four) n

theorem stage_succ (a : Ordinal.{0}) (n : ℕ) : stage a (n+1) = epsilonAbove (stage a n) := rfl

theorem strict (a : Ordinal.{0}) (n : ℕ) : stage a n < ceilingE a :=
  (epsilonAbove_lt (stage a n)).trans_le (Ordinal.le_iSup (stage a) (n+1))

theorem gt (a : Ordinal.{0}) : a < ceilingE a := strict a 0

theorem limit (a : Ordinal.{0}) : Limit (ceilingE a) := by
  have u : (⨆ n, stage a (n+1)) = ceilingE a := by
    apply le_antisymm (Ordinal.iSup_le fun n => (strict a (n+1)).le)
    exact Ordinal.iSup_le fun n => (epsilonAbove_lt _).le.trans (Ordinal.le_iSup (fun n => stage a (n+1)) n)
  have f : ω ^ ceilingE a = ceilingE a := by rw [← u];exact fixed_sup (fun n => epsilonAbove_fixed _)
  have k : 1 < ceilingE a := (epsilonAbove_lt 1).trans_le (Powers.least _ f)
  refine ⟨k,f,fun b h => ?_⟩
  obtain ⟨n,e⟩ := Ordinal.lt_iSup_iff.mp h
  exact (epsilonAbove_le (e.trans (epsilonAbove_lt _)) (epsilonAbove_fixed _)).trans_lt (strict a (n+1))

theorem least (d : Limit o) (l : a < o) : ceilingE a ≤ o := by
  apply Ordinal.iSup_le;intro i;apply le_of_lt
  induction i with
  | zero => exact l
  | succ i ih => exact d.2.2 _ ih

theorem tower_y (p : Data) (n : ℕ) : (tower p n).1 = p.1 ++ List.replicate n 4 := by
  induction n with
  | zero => simp [tower]
  | succ n ih => change (tower p n).1 ++ [4] = _;rw [ih,List.replicate_succ',List.append_assoc]

theorem tower_b (p : Data) (n : ℕ) : Figure.cols (tower p n) = Figure.cols p ++ List.replicate n duo := by
  induction n with
  | zero => simp [tower]
  | succ n ih =>
    change Figure.cols (four (tower p n)) = _
    rw [Figure.Gate.Fall.four_cols,ih,List.replicate_succ',List.append_assoc];rfl

def At (K : ℕ) (p : Data) (a : Ordinal.{0}) := ∃ s x, p = raw s x ∧ Inner K (raw s x) ∧ R x = a ∧ Base a

theorem At.key {i : Powers.Key} (h : Powers.AtKey i K a) (m : Base a) : At K (Powers.key i K) a := by
  obtain ⟨s,x,_,_,r,d,_⟩ := Powers.cert i K
  obtain ⟨y,u,l⟩ := h
  obtain rfl : y = x := Subtype.ext (Subtype.ext (u.symm.trans (congrArg Prod.snd r)))
  exact ⟨_,_,r,r ▸ d,l,m⟩

theorem At.upper (h : At K p a) (lo : o ≤ J K)
    (b : ∀ n s x, tower p n = raw s x → Index K (raw s x) → R x < o) (n : ℕ) :
    At K (tower p n) (stage a n) ∧ stage a n < o := by
  induction n with
  | zero =>
    refine ⟨h,?_⟩;obtain ⟨_,_,e,c,rfl,_⟩ := h;exact b 0 _ _ e c.1.1
  | succ n ih =>
    obtain ⟨⟨s,x,e,c,f,g⟩,_⟩ := ih
    have d := cert c ((deep c).mpr (f ▸ g))
    obtain ⟨t,y,v⟩ := door d
    have j := v.eq ▸ d.top
    have k : tower p (n+1) = raw t y := (congrArg four e).trans v.eq
    have u := b (n+1) _ _ k j
    have r : R y = stage a (n+1) := by rw [stage_succ,← f,v.rank]
    exact ⟨⟨_,_,k,Beyond.inner_of j (u.trans_le lo),r,.inr (epsilonAbove_fixed _)⟩,r.symm.trans_lt u⟩

theorem At.byWord (h : At K p a) (w : Window K t.val.val) (k : index t = o)
    (b : ∀ n, (tower p n).1 < t.val.val) : ceilingE a ≤ o := by
  have l : o < J K := k.symm.trans_lt (Level.bounded w)
  apply Ordinal.iSup_le;intro n;apply le_of_lt
  refine (h.upper l.le ?_ n).2
  intro j v y e d
  have m := b j;rw [e] at m
  have z : rho v < rho t := by rw [R5Global.less];exact m
  rw [d.info.2,← core t,(Level.slice w).rank] at z
  exact (Level.exponent (K:=K) z).trans_eq k

theorem At.all (h : At K p a) (b : ceilingE a ≤ J K) (n : ℕ) : At K (tower p n) (stage a n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨s,x,e,c,f,g⟩ := ih
    have d := cert c ((deep c).mpr (f ▸ g))
    obtain ⟨t,y,v⟩ := door d
    have r : R y = stage a (n+1) := by rw [stage_succ,← f,v.rank]
    exact ⟨_,_,(congrArg four e).trans v.eq,Beyond.inner_of (v.eq ▸ d.top)
      (r.trans_lt ((strict a (n+1)).trans_le b)),r,.inr (epsilonAbove_fixed _)⟩

end R5Global.Layers.Eps
