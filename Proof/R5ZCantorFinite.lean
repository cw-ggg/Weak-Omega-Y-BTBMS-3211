import R5ZCantorExchange
import R5ZFanDouble
/-! Finite epsilon indices as used by arithmetic.hpp and convert.cpp. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Cantor.Small
open R5WReselectReview (Cut)
open R5Global.Layers.Eps (stage ceilingE stage_succ strict)
open R5ZFan (finite finite_rank fixed_gt)
open R5TriProbe (R)
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
open OmegaY.Normalization (rank generated_rank)
open OmegaY.PTO (rho)
open OneY.PairPTO (epsilonAbove epsilonAbove_lt epsilonAbove_le epsilonAbove_fixed)
open Ordinal hiding zero
open scoped Ordinal
open R5Translator (EqualRank Translation)
open BTBMS (Forest)
open Weak (Word)
open Roots (raw)

def weak (i : ℕ) : Word := [1,2] ++ List.replicate (i+1) 4
noncomputable def score (i : ℕ) := stage 1 (i+1)
noncomputable def limit := ceilingE 1

theorem epsilon (n : ℕ) : ω ^ score n = score n := epsilonAbove_fixed _

theorem increase : StrictMono score := strictMono_nat_of_lt_succ fun _ => epsilonAbove_lt _

theorem range {v : Ordinal.{0}} (e : ω ^ v = v) : (∃ i, score i = v) ↔ v < limit := by
  refine ⟨by rintro ⟨i,rfl⟩;exact strict _ _,fun h => ?_⟩
  obtain ⟨n,w⟩ := Ordinal.lt_iSup_iff.mp h
  induction n with
  | zero => exact ((fixed_gt e).not_ge w.le).elim
  | succ n ih =>
    rcases lt_trichotomy v (stage 1 n) with l|g|l
    · exact ih l
    · cases n with
      | zero => exact ((fixed_gt e).ne' g).elim
      | succ n => exact ⟨n,g.symm⟩
    · exact (w.not_ge (epsilonAbove_le l e)).elim

theorem head (n : ℕ) : ∃ t : Expr, t.val = weak n ∧ Letter.Strong t ∧ Letter.Relative t ∧
    rank t = score n := by
  induction n with
  | zero =>
    obtain ⟨s,e,h⟩ := Weak.base_head
    have p : Thin.Head s := .inl e
    obtain ⟨t,w,g⟩ := p.four
    refine ⟨t,by rw [w,e];rfl,g,Thin.four_relative p h w,?_⟩
    rw [Thin.four_rank p h w,Thin.atom,if_pos e]
    change epsilonAbove 0 = epsilonAbove 1
    exact le_antisymm (epsilonAbove_le (zero_lt_one.trans (epsilonAbove_lt 1)) (epsilonAbove_fixed _))
      (epsilonAbove_le (fixed_gt (epsilonAbove_fixed _)) (epsilonAbove_fixed _))
  | succ n ih =>
    obtain ⟨s,e,u,h,r⟩ := ih
    have p : Thin.Head s := .inr u
    obtain ⟨t,w,g⟩ := p.four
    refine ⟨t,?_,g,Thin.four_relative p h w,?_⟩
    · rw [w,e];unfold weak;conv => rhs;rw [List.replicate_succ',← List.append_assoc]
    have d : s.val ≠ [1,2] := by rw [e];simp [weak]
    rw [Thin.four_rank p h w,Thin.atom,if_neg d,r];rfl

theorem nativeY (n : ℕ) : ∃ x : GeneratedExpr, raw x = weak n ∧ rho x = score n := by
  obtain ⟨s,r,u,h,g⟩ := head n
  have b : s.val.take 3 = [1,2,4] := by rw [r,weak,List.replicate_succ];rfl
  have y := Letter.thin_four u.toThin h b
  exact ⟨⟨s,y⟩,r,(generated_rank ⟨s,y⟩).symm.trans g⟩

theorem nativeB (n : ℕ) : ∃ x : Cut, x.val.val = finite n ∧ R x = score n := by
  obtain ⟨x,e,_,r⟩ := finite_rank n
  exact ⟨x,e.symm,r⟩

theorem paired (n : ℕ) : EqualRank (weak n) (finite n) := by
  obtain ⟨x,e,h⟩ := nativeY n
  obtain ⟨y,v,g⟩ := nativeB n
  exact ⟨x,y,e,v,h.trans g.symm⟩

/-- The prefixes are also checked so that these functions can reject malformed raw names. -/
def indexY (w : Word) : Option ℕ :=
  let n := w.length - 3
  if w = weak n then some n else none

def indexB (x : Forest) : Option ℕ :=
  let n := x.cols.length - 2
  if x = finite n then some n else none

theorem readY (i : ℕ) : indexY (weak i) = some i := by
  have l : (weak i).length - 3 = i := by simp [weak]
  simp [indexY,l]

theorem readB (i : ℕ) : indexB (finite i) = some i := by
  have l : (finite i).cols.length - 2 = i := by simp [finite,BTBMS.Tree.cols]
  simp [indexB,l]

theorem weak_iff {w : Word} {i : ℕ} : indexY w = some i ↔ w = weak i := by
  refine ⟨?_,by rintro rfl;exact readY _⟩
  simp only [indexY];split
  · rename_i e;intro h;rw [← Option.some.inj h];exact e
  simp

theorem ordinary_iff {x : Forest} {i : ℕ} : indexB x = some i ↔ x = finite i := by
  refine ⟨?_,by rintro rfl;exact readB _⟩
  simp only [indexB];split
  · rename_i e;intro h;rw [← Option.some.inj h];exact e
  simp

def moveY (w : Word) := (indexY w).map finite
def moveB (x : Forest) := (indexB x).map weak

theorem move_iff {w : Word} {x : Forest} : moveY w = some x ↔ ∃ i, w = weak i ∧ x = finite i := by
  simp only [moveY,Option.map_eq_some_iff,weak_iff,eq_comm (a:=x)]

def leavesMap : Translation where
  toOrdinary := moveY
  toWeak := moveB
  inverse w x := by
    rw [move_iff,moveB,Option.map_eq_some_iff]
    exact exists_congr fun _ => by rw [ordinary_iff,and_comm,eq_comm (a:=w)]
  sound h := by
    obtain ⟨n,rfl,rfl⟩ := move_iff.mp h
    exact paired n

theorem scoreY (i : ℕ) : Y.score (weak i) = score i := by
  obtain ⟨x,e,h⟩ := nativeY i
  rw [← e];exact (y_score x).trans h

theorem scoreB (i : ℕ) : B.score (finite i) = score i := by
  obtain ⟨x,e,h⟩ := nativeB i
  rw [← e];exact (b_score x).trans h

theorem exactY {w : Word} (e : ω ^ Y.score w = Y.score w) :
    (∃ x, leavesMap.toOrdinary w = some x) ↔ Y.score w < limit := by
  rw [← range e]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨n,rfl,_⟩ := move_iff.mp h
    exact ⟨n,(scoreY _).symm⟩
  rintro ⟨i,q⟩
  have r := Y.identify _ _ e (q.symm.trans (scoreY i).symm)
  exact ⟨_,move_iff.mpr ⟨i,r,rfl⟩⟩

theorem exactB {x : Forest} (e : ω ^ B.score x = B.score x) :
    (∃ w, leavesMap.toWeak x = some w) ↔ B.score x < limit := by
  rw [← range e]
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨n,_,rfl⟩ := move_iff.mp ((leavesMap.inverse _ _).mpr h)
    exact ⟨n,(scoreB _).symm⟩
  rintro ⟨i,q⟩
  have r := B.identify _ _ e (q.symm.trans (scoreB i).symm)
  exact ⟨_,(leavesMap.inverse _ _).mp (move_iff.mpr ⟨i,rfl,r⟩)⟩

end R5Z.Cantor.Small
