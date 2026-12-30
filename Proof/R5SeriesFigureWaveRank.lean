import R5SeriesFigureWaveRepeat

/-! 任意完整单出口之后的 ε 迭代及其真正上确界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate.Wave
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (child code)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Nest (Matched)
open Fall (Mark four)
open OneY.PairPTO (epsilonAbove)
open R5Translator (EqualRank)
variable {K j r n m : ℕ} {y v w : GeneratedExpr} {x z t : Cut} {p q s : Data}

theorem step (b : Mark K j r p s) (n : ℕ) : (row s n).2 < (row s (n+1)).2 := by
  rw [row_succ]
  obtain ⟨c,d⟩ := (floor b n).matched
  apply (lt c.rank d.rank).mp
  exact (List.lt_iff_lex_lt _ _).mpr (by simpa only [List.append_nil,four] using
    (List.Lex.append_left (fun a b : ℕ => a < b) (t₁:=[]) (t₂:=[4]) .nil (row s n).1))

theorem order (b : Mark K j r p s) : StrictMono (fun n => (row s n).2) := strictMono_nat_of_lt_succ (step b)

theorem under (b : Mark K j r p s) (n : ℕ) : (row s n).2 < (peak s).2 := by
  apply (step b n).trans
  obtain ⟨_,_,_,_,_,_,rfl,h⟩ := bound_pair b
  rw [h.value,h.child_eq]
  exact (Nest.rank_lt _ _).mp (R5PointAnchor.smaller (by rw [h.column];simp) _)

theorem higher (b : Mark K j r p s) : (four s).2 < (peak s).2 := by rw [← row_one];exact under b 1

theorem bottom_peak (b : Mark K j r p s) : s.2 < (peak s).2 := (Fall.four_lt b).trans (higher b)

theorem low (b : Mark K j r p s) : (peak s).2 < p.2 := by
  obtain ⟨q,d,e,_⟩ := b.expansion
  have u := (d.window b.roof b.pos).high
  have h : (peak s).1 < q.1 := by
    rw [e,peak];exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (.rel b.height) _)
  exact (lt (matched b).rank b.roof.good.rank).mp (h.trans u)

theorem short (b : Mark K j r p s) : Short K (peak s) :=
  ⟨.matched (matched b),(low b).trans (All.double b.roof.good).below⟩

theorem row_short (b : Mark K j r p s) (n : ℕ) : Short K (row s n) :=
  ⟨.matched (floor b n).matched.1,(under b n).trans (short b).2⟩

theorem cofinal (b : Mark K j r p s) (h : q.2 = z.val.val) (l : q.2 < (peak s).2) :
    ∃ n, q.2 ≤ (row s (n+1)).2 := by
  obtain ⟨_,_,_,_,_,t,rfl,d⟩ := bound_pair b
  rw [d.value,h] at l
  obtain ⟨n,f⟩ := R5PointAnchor.cofinal ((Nest.rank_lt t z).mpr l)
  refine ⟨n,?_⟩
  rw [h,d.child_eq];exact le_of_not_gt fun g => f.not_gt ((Nest.rank_lt _ _).mpr g)

theorem price (b : Mark K j r p (raw v z)) (n : ℕ) :
    ∃ u d, row (raw v z) n = raw u d ∧ R d = epsilonAbove^[n] (R z) := by
  induction n with
  | zero => exact ⟨v,z,row_zero _,rfl⟩
  | succ n ih =>
    obtain ⟨w,t,h,d⟩ := ih
    obtain ⟨_,_,y,x,g,e,m⟩ := (floor b n).rank
    obtain ⟨rfl,rfl⟩ := Nest.raw_inj (g.symm.trans h)
    exact ⟨y,x,by rw [row_succ,e],by rw [m,d,Function.iterate_succ_apply']⟩

theorem rank (b : Mark K j r p s) : ∃ v z w t, s = raw v z ∧ peak s = raw w t ∧
    (∀ n, R (child t n) = epsilonAbove^[n+1] (R z)) ∧ R t = ⨆ n : ℕ, epsilonAbove^[n+1] (R z) := by
  obtain ⟨v,z,_,_,w,t,rfl,d⟩ := bound_pair b
  have h (n : ℕ) : R (child t n) = epsilonAbove^[n+1] (R z) := by
    obtain ⟨_,_,e,f⟩ := price b (n+1)
    obtain ⟨rfl,rfl⟩ := Nest.raw_inj (e.symm.trans (d.child_eq n));exact f
  refine ⟨_,_,_,_,rfl,d.value,h,?_⟩
  rw [R5PointAnchor.rank_limit (x:=t) ⟨_,_,_,_,d.column⟩]
  exact congrArg iSup (funext h)

end R5Series.Figure.Gate.Wave
