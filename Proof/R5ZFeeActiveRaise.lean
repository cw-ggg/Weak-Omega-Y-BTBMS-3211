import R5ZFeeActivePeers
/-! 原表同胞比较自动覆盖左试写，含早于试写根的起点。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest.Active
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n : ℕ} {h g H : Addr} {T : Symbol}
variable {y z L X : ℕ}

theorem raised_match (o : A.Ordered) (f : First C q d j) (p : A.Peak (k+L) H q)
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
  have y := f.time (a:=x) (L:=L) (k:=k) ⟨u.width,aq,B,slide,atC,gt,eq⟩
  have := f.over.start;omega

theorem no_match (o : C.Ordered) (f : First C q d j) (l : 0 < L)
    (a : x+L ≤ q) (e : k+L = q+d) (s : C.Slide C x L (k+1)) (b : Until C x L (j+d)) : False := by
  have h := f.over.start
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' (show L ≤ q by omega)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (show L ≤ j by omega)
  obtain rfl : k = r+d := by omega
  exact no_match_aux o f l (by omega : x ≤ r) s b

theorem raised_returns (o : A.Ordered) (r : C.Ordered) (f : First C q d j)
    (p : A.Peak (q+d) H q) (t : C.Same p.down (q+d+1)) (a : A.n = q+d+1)
    (b : C g q (q+d)) (c : Returns C) : Returns A := by
  apply to_returns o
  intro x L k peers y u
  have z := u.bound_end
  have l := u.start
  have z0 := f.over.start
  have ab := (t.restrict (Nat.le_succ _)).trans p.down_same
  rcases (show k+L ≤ q+d by omega).lt_or_eq with v|v
  · have := f.time (u.change (ab.restrict v));omega
  have xy : x < x+L := by have := u.width;omega
  have y0 : x+L < q+d := by omega
  have xp : x < q := by
    by_contra! h
    exact f.raised_local o a p t rfl h u
  rw [v] at y
  have m : x+L ≤ q := by
    by_contra! h
    have h0 := (show A.BelowCol q (q+d) from ⟨_,p.bit⟩).chain y h
    have e := record_same (peers.equal o)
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
  have old := peers.prefix ab.symm (by omega) (Table.bound b).le o r xy y0
  have end0 := old.clear r c u.width u0
  generalize z1 : q+d = z' at p t
  rw [← v] at z1
  subst z'
  exact no_match r f u.width m v (raised_match o f p t v u) end0
end
end R5Z.Fee.Pieces.Forest.Active
