import R5ZFeeBoundaryExample
/-! 五项相对前件不蕴含同列底树不增。两个周期在同一处失败。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tie
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer Cert
open OmegaY.Expansion.Dynamics (Expr)
noncomputable section

def grid : Grid := fun j =>
  let a := (publicRow,2) :: Cert.low 2 ++ base
  let b := fun i => [(Cert.single i 0,i),(publicRow,i)] ++ Cert.low i ++ a
  [[],[(ground,0)],base,a,b 3,a,b 5,
    [(Cert.single 6 1,6),(Cert.single 6 0,6),(Cert.single 5 0,6),(publicRow,6)] ++ Cert.low 6 ++ b 5][j]?.getD []

def weight (z : Cert.Cell) : ℕ :=
  if z.1 = ground then [1,1,2,4,1,4,8][z.2]?.getD 1
  else if z.1 = secondRow then [1,1,1,2,1,2,4][z.2]?.getD 1
  else if z.1 = publicRow ∧ z.2 = 6 then 2 else 1

theorem real : ∃ s : Expr, s.val = [1,2,4,8,16,8,16,33] ∧ (code s).bit = Cert.bit grid ∧
    ∀ j < 8, records (code s) j = symbol grid j := by
  have v : ∀ j, Cert.test grid 8 j := by
    intro j
    by_cases h : j < 8
    · have a : (List.range 8).all (Cert.test grid 8) := by decide +kernel
      exact List.all_eq_true.mp a _ (List.mem_range.mpr h)
    have r : grid j = [] := by rw [grid,List.getElem?_eq_none (by change 8 ≤ j;omega)];rfl
    simp [Cert.test,domTest,r]
  have a : ∀ j ∈ List.range 8, weightCheck grid weight j = true ∧ (grid j).Nodup := by decide +kernel
  have k : ∀ j ∈ List.range 8, (symbol grid j).Pairwise (· > ·) := by decide +kernel
  obtain ⟨A,b,l,o⟩ := verified v
  obtain ⟨s,rfl⟩ := o.represent
  refine ⟨s,?_,b,fun j t => record b j (k _ (List.mem_range.mpr t))⟩
  rw [Cert.digits b ((code_n _).symm.trans l) (W:=weight) (by simpa using a) rfl]
  decide +kernel

variable {A : Table} {i j : ℕ}
local instance : DecidableEq Addr := fun a b => LinearOrder.toDecidableEq a b
theorem link (b : A.bit = Cert.bit grid) (t : ret grid i j) : A.Return i j := by
  intro g x l
  rw [b];unfold Cert.bit
  rw [ret,List.all_eq_true] at t
  exact ⟨fun a => (of_decide_eq_true (t (g,x) (List.mem_append.mpr (.inl a))) l).mp a,
    fun a => (of_decide_eq_true (t (g,x) (List.mem_append.mpr (.inr a))) l).mpr a⟩

def before : Grid := fun j => if j < 7 then grid j else []

theorem allowed (b : A.bit = Cert.bit grid) (o : A.Ordered) (l : A.n = 8) : Local (A.take 7) 2 := by
  have h : (A.take 7).bit = Cert.bit before := by
    funext g i j
    by_cases t : j < 7
    · exact propext (by rw [take_same A 7 t,b];unfold Cert.bit before;rw [if_pos t])
    apply propext
    refine iff_of_false (fun e => t ?_) (by simp [Cert.bit,before,t])
    have m := Table.bound e
    rw [take_n] at m;omega
  have a : ∀ j ∈ List.range 7, (symbol before j).Pairwise (· > ·) := by decide +kernel
  exact Cert.inside (n:=7) h (by rw [take_n,l];rfl) (o.take 7) (by simpa using a) (by decide +kernel)

theorem first (b : A.bit = Cert.bit grid) (o : A.Ordered) (l : A.n = 8)
    (r : ∀ j < 8, records A j = symbol grid j) : FirstFrom A 2 5 1 6 := by
  refine ⟨by decide,?_,?_,fun ⦃_ _ _⦄ _ v _ => v.width,?_⟩
  · refine (over_iff o (link b (i:=5) (j:=5+1) (by decide +kernel)) (by decide)).mpr
      ⟨by decide,by omega,by intros;omega,?_⟩
    rw [r _ (by decide),r _ (by decide)];decide +kernel
  · intro x d k a t
    by_contra! e
    exact allowed b o l a (t.change ((take_same _ _).restrict e))
  intro x t;have := t.start;omega
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tie
