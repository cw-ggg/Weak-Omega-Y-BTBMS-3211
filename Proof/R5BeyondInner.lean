import R5Higher
import R5SeriesFigureFallFamily
/-! 本层的局部指数。窗口内全部正指标都在本层末 8 以下。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Layers.Beyond
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index Roof pack Occupied)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window low Can)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY massY massB)
open R5Series.Figure.Gate.Zero (Clean Fits add)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank chambers)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K j r n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}

def Inner (K : ℕ) (p : Data) := Short K p ∧ p.2 < Jump.front K

def up (K : ℕ) (p : Data) : Data := (p.1,place K p.2)

def strip (p : Data) : Data := (p.1,unplace p.2)

theorem undo (K : ℕ) (p : Data) : strip (up K p) = p := Prod.ext rfl (Level.recover _ _)

theorem inner (a : Short K (raw s x)) : Inner K (raw s x) ↔ R x < J K := by
  rw [Inner,and_iff_right a,← Jump.rawJ,J,jump_eq];exact (Figure.Nest.rank_lt _ _).symm

theorem inner_of (a : Index K (raw s x)) (l : R x < J K) : Inner K (raw s x) := by
  have d : Short K (raw s x) := ⟨a,(Figure.Nest.rank_lt _ _).mp (l.trans (Higher.aboveJ K))⟩
  exact (inner d).mpr l

theorem first (a : Window K s.val.val) : low K < s.val.val ↔ 0 < index s := by
  let t := OmegaY.PTO.root (K+2)
  have d : index t = 0 := wt_empty (base_size _).le
  change t.val.val < s.val.val ↔ _
  unfold index at d ⊢;rw [← R5Global.less,Level.equal (s:=t) (Exponents.stamp_window _) a,d]

def Check (K : ℕ) (w : List ℕ) := Window K w ∧ low K < w
instance (K : ℕ) (w : List ℕ) : Decidable (Check K w) := by unfold Check Window Atom;infer_instance

theorem lift_up (a : Inner K p) : EqualRank (up K p).1 (up K p).2 ∧ Check K p.1 ∧
    tag p.1 = K ∧ tierB (up K p).2 = K := by
  obtain ⟨s,x,rfl,d⟩ := Figure.Gate.Zero.real a.1
  obtain ⟨v,e,_⟩ := Figure.Gate.Zero.slice d
  have l := (inner d).mp a
  have b := Exponents.win v (e.trans_lt l)
  obtain ⟨y,h,z,u⟩ := Level.ordinary l
  exact ⟨⟨s,y,rfl,h,d.1.info.2.trans z.symm⟩,⟨b,(first b).mpr (d.1.info.1.trans_eq e.symm)⟩,
    Power.tier b,by rw [up,raw,← h];exact Level.tier u⟩

theorem extract (e : EqualRank p.1 p.2) (d : Check K p.1) : Inner K (strip p) ∧ p = up K (strip p) := by
  obtain ⟨s,x,u,v,m⟩ := e
  obtain rfl : p = raw s x := Prod.ext u.symm v.symm
  obtain ⟨z,h,b,f⟩ := Level.paired d.1 m
  have t : strip (raw s x) = raw s z := Prod.ext rfl f
  rw [t]
  refine ⟨inner_of ⟨s,z,rfl,((first d.1).mp d.2).trans_eq h.symm,?_⟩ (h.trans_lt (Level.bounded d.1)),Prod.ext rfl b⟩
  rw [← core,(Level.slice d.1).rank,h]

theorem size (a : Inner K p) : massY (up K p).1 = p.1.length + K ∧
    massB (up K p).2 = width p + 2 + K := by
  obtain ⟨_,_,v,b⟩ := lift_up a
  unfold massY massB;rw [b,up,v,Exponents.sizeB,Figure.Nest.Floor.wide];exact ⟨rfl,rfl⟩

theorem inner_add (a : Inner K p) (b : Inner K q) (c : Fits p q) : Inner K (Figure.Gate.Zero.add p q) := by
  obtain ⟨s,x,rfl,d⟩ := Figure.Gate.Zero.real a.1
  obtain ⟨t,y,rfl,v⟩ := Figure.Gate.Zero.real b.1
  obtain ⟨_,_,e,h,z⟩ := Figure.Gate.Zero.add_rank d c.1 v ((Figure.Gate.Zero.below d c.1 v.1).mpr c.2)
  rw [e,inner h,z]
  have j : IsPrincipal (· + ·) (J K) := by
    rw [J,entry_rank (by omega : 1 ≤ K+2),← OneY.PairPTO.epsilonAbove_fixed];exact isPrincipal_add_omega0_opow _
  exact j ((inner d).mp a) ((inner v).mp b)

theorem inner_parts (a : Short K p) (b : Short K q) (c : Fits p q) (h : Inner K (Figure.Gate.Zero.add p q)) :
    Inner K p ∧ Inner K q := by
  obtain ⟨s,x,e,d⟩ := Figure.Gate.Zero.real h.1
  have u := Higher.lower_add a b c (o:=J K) ⟨_,_,e,d,(inner d).mp (e ▸ h)⟩
  obtain ⟨_,_,rfl,r,l⟩ := u.1
  obtain ⟨_,_,rfl,t,k⟩ := u.2
  exact ⟨(inner r).mpr l,(inner t).mpr k⟩

end R5Global.Layers.Beyond
