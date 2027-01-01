import R5ZBareReverseTiles
/-! 双层表比较和定宽上界。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZBareReverse
open OneY.Normalization OneY.Normalization.Table
open R5ZFullPairRank.Copy (t size capParent)
variable {A B : Table} {n i j q : ℕ}

theorem Fit.le (a : Fit A B A.n) (w : A.n = B.n) : A.rho ≤ B.rho := by
  induction B using Table.wellFounded.transGen.induction generalizing A with
  | h B ih =>
    apply Table.le_of_children
    intro X e
    cases e with
    | @pop _ x l _ =>
      have s := goes_take (A:=B) (w.symm.trans l)
      have u : (A.take x).n = x := by simp [l]
      have b : (A.take x).n = (B.take x).n := by simp [w]
      apply lt_of_le_of_lt (ih _ (.single s) _ b) (Table.step_lt s)
      rw [u];exact a.restrict (take_same _ _) (take_same _ _) (by omega)
    | @copy _ C x K g y m l p h v =>
      have j : B.n = x+1 := w.symm.trans l
      rw [l] at a
      rcases split_last B x with bad|⟨L,u,z,r⟩
      · have k := a.left.height (Nat.lt_succ_self x) p.bit
        rcases k.eq_or_lt with rfl|k
        · obtain ⟨_,s⟩ := a.high (Nat.lt_succ_self x) p.bit
          exact (bad s).elim
        obtain rfl : K = 0 := by omega
        exact (bad (a.low (Nat.lt_succ_self x) p.bit)).elim
      by_cases align : Align K g y L u z
      · obtain ⟨rfl,rfl,eq⟩ := align
        obtain ⟨D,d,e⟩ := r.build m
        have dv : border x y m ≤ D.n := by omega
        have s := Goes.copy j r d dv
        have b : (C.take (border x y m)).n = (D.take (border x y m)).n := by
          rw [take_n,take_n,Nat.min_eq_left v,Nat.min_eq_left dv]
        apply lt_of_le_of_lt (ih _ (.single s) _ b) (Table.step_lt s)
        rw [take_n,Nat.min_eq_left v]
        exact ((a.down p r eq).tiles p.left (fun _ _ e => a.left.closed p e)
          (fun _ _ e => a.right.closed r e) h d).restrict (take_same _ _) (take_same _ _) (Nat.le_succ _)
      have g := a.lower p r align
      have f := ih _ (r.desc j) (A:=A) (by rw [l];exact g) l
      exact (Table.step_lt (.copy l p h v)).trans_le (f.trans (desc_lt (r.desc j)).le)

abbrev grid (n : ℕ) := code (t false n)

theorem grid_single (n : ℕ) : Single (grid n) (grid n).n := by
  constructor
  · intro k q i j l e
    obtain ⟨r,p,_⟩ := (code_iff l).mp e
    obtain ⟨_,a⟩ := (graph _ _).parent_exists _ _ (height_from_ancestor p)
    exact R5ZHZYMountain.bare_layer l a
  intro q r i v j l e f
  obtain ⟨u,p,b⟩ := (code_iff l).mp e
  obtain ⟨w,s,c⟩ := (code_iff l).mp f
  have ht : (graph (t false n) 1).height j = 1 :=
    R5ZFullPairRank.Copy.capHeight (Nat.zero_lt_of_lt p.lt) l
  have := height_from_ancestor p
  have := height_from_ancestor s
  rw [show u = w by omega] at b
  exact b.symm.trans c

theorem grid_high (l : j < (grid n).n) (h : i < j) : ∃ r, grid n 1 r i j := by
  induction h with
  | refl => exact ⟨_,(code_iff l).mpr ⟨0,.direct (capParent l),rfl⟩⟩
  | @step j h ih =>
    obtain ⟨r,p⟩ := ih ((Nat.lt_succ_self j).trans l)
    obtain ⟨a,e,b⟩ := (code_iff ((Nat.lt_succ_self j).trans l)).mp p
    have ht : (graph (t false n) 1).height j = 1 :=
      R5ZFullPairRank.Copy.capHeight (Nat.zero_lt_of_lt h) ((Nat.lt_succ_self j).trans l)
    have := height_from_ancestor e
    obtain rfl : a = 0 := by omega
    exact ⟨_,(code_iff l).mpr ⟨0,.step e (capParent l),rfl⟩⟩

theorem grid_low (l : j < (grid n).n) (h : i < j) (s : q ≤ i) : grid n 0 q i j := by
  obtain ⟨_,p⟩ := grid_high l h
  have e := Table.layer p (Nat.zero_lt_one)
  rcases s.eq_or_lt with rfl|v
  · exact e
  obtain ⟨_,b⟩ := grid_high (h.trans l) v
  exact Table.refine e (Table.layer b Nat.zero_lt_one)

open R5ZFullPairRank (y)
open OmegaY.PTO (rho)
open R5ZYLiftPosition (point)

theorem Single.bound (a : Single A A.n) (w : A.n ≤ n+2) :
    A.rho ≤ OmegaY.PTO.rho (y false n) := by
  have le : A.n ≤ (grid n).n := w.trans (size false n).symm.le
  have fit : Fit A (grid n) A.n := ⟨a,(grid_single n).restrict (Same.refl _ _) le,
    fun _ _ _ l e => grid_low (l.trans_le le) (Table.lt e) (Table.le e),
    fun _ _ _ l e => grid_high (l.trans_le le) (Table.lt e)⟩
  have b := fit.restrict (Same.refl _ _) (take_same (grid n) A.n) le_rfl
  rw [←R5ZHZYBare.calibrated,←code_rank]
  exact (b.le (by rw [take_n,Nat.min_eq_left le])).trans (take_le _ _)

theorem Single.lt (a : Single A A.n) : A.rho < OmegaY.PTO.rho (point false) := by
  have h := R5ZFullPairRank.steps false
  rw [←h.2]
  exact (a.bound (n:=A.n) (by omega)).trans_lt ((h.1 (Nat.lt_succ_self _)).trans_le
    (Ordinal.le_iSup (fun i => OmegaY.PTO.rho (y false i)) _))
end R5ZBareReverse
