import R5ZBareScheduleCopy
/-! 可以任意次序提交新的较小验史码，无须预知随后到达的码。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZBareSchedule
open OneY.PairPTO R5ZBareClock Ordinal
noncomputable section
attribute [local instance] wo
variable {g x i j : domain} {s : Set domain} {w k m : ℕ} {E : Scores} {p : ℕ → ℕ}

structure Chart (s : Set domain) (w : ℕ) (E : Scores) (p : ℕ → ℕ) : Prop where
  safe : Safe w E
  placed : ∀ i ∈ s, ∃ c, Seat w E c (p i.val) (typein lt i) ∧ ∀ j ∈ s, lt j i → p j.val < c

theorem Chart.below (h : Chart s w E p) (a : i ∈ s) : p i.val < w := by
  obtain ⟨_,d,_⟩ := h.placed _ a
  exact d.bounds.2

theorem Chart.increasing (h : Chart s w E p) (a : i ∈ s) (b : j ∈ s) (l : lt i j) :
    p i.val < p j.val := by
  obtain ⟨_,d,t⟩ := h.placed _ b
  exact (t _ a l).trans_le d.bounds.1

theorem Chart.add (h : Chart s w E p) (fresh : x ∉ s) (top : g ∈ s) (l : lt x g) :
    ∃ v F q e, Scores.Prepare 2 w E v F e ∧ Chart (insert x s) v F q ∧
      ∀ i ∈ s, q i.val = e (p i.val) := by
  obtain ⟨i,⟨si,xi⟩,least⟩ := (IsWellFounded.wf (r:=lt)).has_min {j | j ∈ s ∧ lt x j} ⟨g,top,l⟩
  obtain ⟨c,a,t⟩ := h.placed i si
  obtain ⟨v,F,e,z,d,b,zc,r,left⟩ := a.split h.safe ((typein_lt_typein _).mpr xi)
  let q (n : ℕ) := if n = x.val then z else e (p n)
  have old (j) (sj : j ∈ s) : q j.val = e (p j.val) := by
    exact if_neg (fun h => fresh ((show j = x from Subtype.ext h) ▸ sj))
  have qx : q x.val = z := if_pos rfl
  refine ⟨v,F,q,e,d.run,⟨d.safe,?_⟩,old⟩
  rintro j (rfl|sj)
  · rw [qx]
    refine ⟨c,b,?_⟩
    rintro k (rfl|sk) kj
    · exact (irrefl _ kj).elim
    rw [old k sk]
    exact left _ (t k sk (_root_.trans kj xi))
  rw [old j sj]
  rcases trichotomous_of lt j i with ji|rfl|ij
  · obtain ⟨m,M,L⟩ := h.placed _ sj
    refine ⟨e m,d.save M (.inl (t _ sj ji)),?_⟩
    rintro k (rfl|sk) kj
    · exact (least _ ⟨sj,kj⟩ ji).elim
    rw [old k sk]
    exact d.run.strict (L _ sk kj)
  · refine ⟨e c,r,?_⟩
    rintro k (rfl|sk) kj
    · rwa [qx]
    rw [old k sk]
    exact d.run.strict (t _ sk kj)
  obtain ⟨m,M,L⟩ := h.placed _ sj
  have boundary := L _ si ij
  refine ⟨e m,d.save M (.inr boundary),?_⟩
  rintro k (rfl|sk) kj
  · rw [qx];exact zc.trans (d.run.strict (a.bounds.1.trans_lt boundary))
  rw [old k sk]
  exact d.run.strict (L _ sk kj)

theorem beginChart (h : typein lt g < clock m) :
    Chart {g} (m+2) first (fun _ => 1+m) := by
  refine ⟨⟨valid_first _,fun _ _ _ _ => Nat.succ_pos _⟩,?_⟩
  rintro i (rfl : i = g)
  have a : Box (m+2) first 1 m first := by
    refine ⟨opening _,by omega,?_⟩
    intro x y l _ _
    change x+1 ≤ 1;omega
  refine ⟨1,⟨m,first,rfl,a,(ready m).2,room (acc m) h⟩,?_⟩
  rintro j (rfl : j = _) ji
  exact (irrefl _ ji).elim
end
end R5ZBareSchedule
