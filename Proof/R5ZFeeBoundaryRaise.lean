import R5ZFeeBoundaryOrder
/-! 同列树序传至升一表。拉回的控制根不早于前同胞。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n y r L : ℕ} {h g H : Addr}

open Active
variable {t : ℕ}
theorem no_match_aux (o : A.Ordered) (f : FirstFrom A 2 (r+L) d (t+L)) (l : 0 < L)
    (xp : 2 ≤ x) (a : x ≤ r) (s : A.Slide A x L (r+d+1)) (b : Until A x L (t+L+d)) : False := by
  have rt := (over_root f.over).1
  have u := backwards a s rt
  have n := f.over.bound_end
  have h := f.over.start
  have w := f.over.width
  obtain ⟨_,_,pre,lt⟩ := (over_iff o rt w).mp f.over
  have hi := (f.within o).2
  have base : A.Return x (x+L) := fun ⦃_ _⦄ y => (s.late (by omega : x < r+d+1) le_rfl y).symm
  have eq : ∀ i, r < i → i ≤ t → records A (i+d) = (records A i).map (moved r d) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro ir it
      have v := record_slide s (a.trans_lt ir) (by omega : i < r+d+1)
      have up : records A (i+d+L) ≤ (records A (i+d)).map (moved x L) := by
        by_contra! c
        apply b (i+d) (by omega)
        refine (over_iff o base l).mpr ⟨by omega,by omega,?_,c⟩
        intro j j0 j1
        rcases le_or_gt j (r+d) with e|e
        · exact record_slide s j0 (Nat.lt_succ_iff.mpr e)
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ j by omega)
        rw [Nat.add_right_comm k d L,pre _ (by omega) (by omega),
          record_slide s (by omega : x < k) (by omega),commute_records a,ih k (by omega) (by omega) (by omega)]
      have low : records A (i+d) ≤ (records A i).map (moved r d) := by
        by_contra! c
        have bad := (over_iff o u w (j:=i)).mpr ⟨ir,by omega,fun j y z => ih j z y (by omega),c⟩
        have := f.time (xp.trans a) bad;omega
      have rev : (records A (i+L)).map (moved (r+L) d) ≤ records A (i+d+L) := by
        rw [Nat.add_right_comm i d L]
        rcases it.eq_or_lt with rfl|y
        · exact lt.le
        exact (pre _ (by omega) (by omega)).symm.le
      rw [v,commute_records a] at rev
      exact le_antisymm low ((map_strict (moved_strict x L)).le_iff_le.mp (rev.trans up))
  have up : records A (t+d+L) ≤ (records A (t+d)).map (moved x L) := by
    by_contra! c
    apply b (t+d) (by omega)
    refine (over_iff o base l).mpr ⟨by omega,by omega,?_,c⟩
    intro j j0 j1
    rcases le_or_gt j (r+d) with e|e
    · exact record_slide s j0 (Nat.lt_succ_iff.mpr e)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ j by omega)
    rw [Nat.add_right_comm k d L,pre _ (by omega) (by omega),
      record_slide s (by omega : x < k) (by omega),commute_records a,eq k (by omega) (by omega)]
  rw [record_slide s (by omega : x < t) (by omega),commute_records a] at lt
  rw [Nat.add_right_comm t d L,eq _ (by omega) le_rfl] at up
  exact lt.not_ge up
theorem raised_match (o : A.Ordered) (xp : 2 ≤ x) (f : FirstFrom C 2 q d j) (p : A.Peak (k+L) H q)
    (t : C.Same p.down (k+L+1)) (e : k+L = q+d) (u : A.Over x L k) :
    C.Slide C x L (k+1) := by
  have ab := (t.restrict (Nat.le_succ _)).trans p.down_same
  obtain ⟨B,m⟩ := move_last u.prior u.start
  obtain ⟨D,s,v,b⟩ := u.failed
  have aq := u.start
  have g := slide_same m.slide s aq.le ((m.pre.trans v.symm).restrict (by omega))
  have h := (g.match_col (Nat.lt_succ_self _) _).dom.trans_earlier b
  have w := p.no_between m.pre (m.ordered o o) h
  have atC := m.pre.trans ab.symm
  have gt := w.trans (t.symm.match_col (Nat.lt_succ_self _) _).dom
  have slide := m.slide.source (ab.restrict (by have := u.width;omega))
  by_cases eq : Agree (col B (k+L)) (col C (k+L)) (k+L)
  · exact slide.target (atC.column eq) (fun i y => by unfold push;split <;> omega)
  have y := f.time (a:=x) (L:=L) (k:=k) xp ⟨u.width,aq,B,slide,atC,gt,eq⟩
  have := f.over.start;omega

theorem no_match (o : C.Ordered) (f : FirstFrom C 2 q d j) (l : 0 < L)
    (x0 : 2 ≤ x) (a : x+L ≤ q) (e : k+L = q+d) (s : C.Slide C x L (k+1)) (b : Until C x L (j+d)) : False := by
  have h := f.over.start
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' (show L ≤ q by omega)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (show L ≤ j by omega)
  obtain rfl : k = r+d := by omega
  exact no_match_aux o f l x0 (by omega : x ≤ r) s b

def Through (A : Table) (X : ℕ) := ∀ ⦃x d i⦄, 2 ≤ x → col A x = col A (x+d) →
  A.BelowCol (x+d) (i+d) → i+d ≤ X → ¬ A.Over x d i

theorem raised_closed (o : A.Ordered) (r : C.Ordered) (f : FirstFrom C 2 q d j)
    (p : A.Peak (q+d) H q) (t : C.Same p.down (q+d+1)) (a : A.n = q+d+1)
    (b : C g q (q+d)) (c : Through C (j+d)) : Closed A := by
  intro x L k x0 eq y u
  have z := u.bound_end
  have l := u.start
  have z0 := f.over.start
  have ab := (t.restrict (Nat.le_succ _)).trans p.down_same
  rcases (show k+L ≤ q+d by omega).lt_or_eq with v|v
  · have := f.time x0 (u.change (ab.restrict v));omega
  have xy : x < x+L := by have := u.width;omega
  have y0 : x+L < q+d := by omega
  have xp : x < q := by
    by_contra! h
    exact f.raised_local o a p t rfl h u
  rw [v] at y
  have m : x+L ≤ q := by
    by_contra! h
    have h0 := (show A.BelowCol q (q+d) from ⟨_,p.bit⟩).chain y h
    have e := eq
    obtain ⟨g,hg⟩ := h0
    have w : A g q x := by change col A x g q;rw [e];exact hg
    exact xp.not_ge (Table.lt w).le
  have u0 : C.BelowCol (x+L) (j+d) := by
    have v0 : C.BelowCol q (q+d) := ⟨_,b⟩
    have v1 := f.branch r v0
    rcases m.eq_or_lt with e|e
    · rw [e];exact v0.trans v1
    obtain ⟨_,h0⟩ := y.chain ⟨_,p.bit⟩ e
    exact (show C.BelowCol (x+L) q from ⟨_,(ab p.left).mpr h0⟩).trans (v0.trans v1)
  have end0 : Until C x L (j+d) := by
    intro i h w
    have e : col C x = col C (x+L) := by rw [ab.colEq (xy.trans y0),ab.colEq y0,eq]
    exact c x0 e (interval r (.inr u0) (Nat.add_lt_add_right w.start _) h) h w
  generalize z1 : q+d = z' at p t
  rw [← v] at z1
  subst z'
  exact no_match r f u.width x0 m v (raised_match o x0 f p t v u) end0
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
