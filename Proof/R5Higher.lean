import R5HigherInterval

/-! 把任何已解的短正指数搬到下一层任意上界内，再由同一程序持续迭代。 -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Layers.Higher
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index Roof pack Occupied)
open R5Series.Figure.Gate.Zero (Side Form CoreY CoreB)
open R5Series.Figure.Gate.Zero.Side (weak ordinary)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window low Can)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY stop)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank chambers)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K j r n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}

def rise (K : ℕ) (p : Data) : Data := ((send K p).1,p.2)

theorem rise_index (a : Short K p) : Index (K+1) (rise K p) ∧ (rise K p).2 < Jump.front (K+1) := by
  obtain ⟨s,x,rfl,b⟩ := Figure.Gate.Zero.real a
  obtain ⟨d,i,_⟩ := raised b
  obtain ⟨t,y,e,f,r⟩ := d
  rw [← e] at i
  obtain ⟨z,k,_,m⟩ := Level.paired i r
  obtain rfl : z = x := Subtype.ext (Subtype.ext (m.symm.trans ((congrArg unplace f).trans (Level.recover _ _))))
  refine ⟨⟨t,z,Prod.ext e.symm rfl,b.1.info.1,?_⟩,?_⟩
  · rw [← core,(Level.slice i).rank,← k]
  rw [← Jump.rawJ]
  apply (Figure.Nest.rank_lt _ _).mp
  rw [← jump_eq];exact (Level.bounded i).trans_eq' k.symm

theorem any_roof (a : Short K p) (w : Roof (K+1) j r q) :
    Short (K+1) (rise K p) ∧ (rise K p).2 < q.2 := by
  obtain ⟨e,t⟩ := rise_index a
  rw [← Jump.rawJ] at t
  have h := ((Figure.Gate.band_iff w.good.rank _).mp (Figure.Gate.Piece.good w.good).band)
  exact ⟨⟨e,(t.trans_le h.1).trans h.2⟩,t.trans_le h.1⟩

theorem rise_at (K : ℕ) (p : Data) : Exponents.Tier.move (send K p) = send (K+1) (rise K p) := by
  have i : tag (send K p).1 = K+1 := Exponents.Tier.tag_change _ _
  rw [Exponents.Tier.move,i,Exponents.Tier.changeB,show unplace (send K p).2 = p.2 from Level.recover _ _];rfl

variable {g : Translation}

def SolvedAt (g : Translation) (K : ℕ) (p : Data) := Short K p ∧ Range g (send K p)

theorem next_roof (a : SolvedAt g K p) (w : Roof (K+1) j r q) :
    SolvedAt g (K+1) (pack j r q (rise K p)) := by
  obtain ⟨b,l⟩ := any_roof a.1 w
  refine ⟨small w b l,.plug w b l ?_⟩
  rw [← rise_at]
  exact .move a.2 (by unfold Can;rw [show tag (send K p).1 = K+1 from Exponents.Tier.tag_change _ _];exact (raised a.1).2.1)

theorem SolvedAt.pair (a : SolvedAt g K p) : Success (run g) (send K p) :=
  Higher.pair g (power g a.2)

def cross (m K : ℕ) (p : Data) : ℕ → Data :=
  Nat.rec (motive:=fun _ => Data) p (fun n u =>
    pack (2+(m+1)) 0 (Figure.Nest.Power.row (K+n+1) (m+1)) (rise (K+n) u))

theorem across (a : SolvedAt g K p) (m n : ℕ) : SolvedAt g (K+n) (cross m K p n) := by
  induction n with
  | zero => exact a
  | succ n ih => exact next_roof ih (Figure.Gate.Zero.row_roof _ m)

theorem family (g : Translation) (K m n : ℕ) :
    Success (run g) (send (K+n) (cross m K (Figure.Nest.Power.cap K) n)) := by
  have d : Form K (Figure.Nest.Power.cap K) := by rw [Figure.Nest.Power.raw_cap];exact five_form _
  exact (across (g:=g) ⟨d.short,.form d⟩ m n).pair

end R5Global.Layers.Higher
