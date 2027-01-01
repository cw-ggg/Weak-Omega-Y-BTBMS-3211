import R5ZFeeRelativeRaise
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Fee.Pieces.Forest.Relative
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
variable {A B C : Table} {q d j k a e L b : ℕ} {s : Expr}

variable {V : Table} {i base r z : ℕ} {h g H : Addr} {word : Expr}

theorem star_compare (w : FirstFrom A base q d j) (o : A.Ordered)
    {p : B.Peak (q+d) h q} (v : Virtual p V) (pre : Same A p.down (q+d+1)) :
    Same V A (j+d) ∧ Dom (col V (j+d)) (col A (j+d)) (j+d) := by
  have t := w.over.start
  have b := (w.within o).2
  have e : q+d-q = d := by omega
  obtain ⟨C,s,u,lt⟩ := w.over.failed
  have f := star_down v pre t (by omega) s (u.restrict (by omega))
  have g := v.peak.down_same
  conv at g => arg 3; rw [push_right p.left.le,e]
  have eq : Same V A (j+d) := (g.symm.restrict b).trans ((f.symm.restrict (by omega)).trans u)
  refine ⟨eq,?_⟩
  have pred := (f.symm.match_col (Nat.lt_succ_self _) _).dom.trans_earlier lt
  rcases b.eq_or_lt with y|y
  · have endPt : j+d = push q (q+d-q) (q+d) := by rw [push_right p.left.le,e,y]
    have z : ∀ i, i = push q (q+d-q) (q+d) → Same V A i →
        Earlier (col v.peak.down i) (col A i) i → Dom (col V i) (col A i) i := by
      rintro _ rfl l h
      rcases l.tri with m|m|m
      · exact m.1
      · exact m.dom
      exact (h.not_ge (v.peak.no_between l.symm o m)).elim
    exact z _ endPt eq pred
  exact (g.symm.match_col y _).dom.trans pred.1

theorem star_strict (w : FirstFrom A base q d j) {p : B.Peak (q+d) H q} (v : Virtual p V)
    (pre : A.Same p.down (q+d+1)) (t : j < q+d) :
    Earlier (col V (j+d)) (col A (j+d)) (j+d) := by
  obtain ⟨C,s,u,lt⟩ := w.over.failed
  have a := w.over.start
  have f := star_down v pre a t.le s (u.restrict (by omega))
  have b := v.peak.down_same
  conv at b => arg 3; rw [push_right p.left.le,show q+d-q = d by omega]
  rw [← b.colEq (by omega : j+d < q+d+d),← f.colEq (Nat.lt_succ_self _)]
  exact lt

theorem target_payment (w : FirstFrom A base q d j) (o : A.Ordered) {p : B.Peak (q+d) H q}
    (v : Virtual p V) (pre : A.Same p.down (q+d+1)) (e : A g q (q+d)) :
    body V (q+d) ≤ body A (q+d) ∧
    (j < q+d → body V (q+d) < body A (q+d)) := by
  have t := w.over.start
  have a := (w.within o).2
  have x := w.branch o ⟨g,e⟩
  have b : V.BelowCol (q+d) (j+d) := by
    have u := v.packed
    rw [show q+d-q = d by omega] at u
    apply (below_shift u t (by omega)).mpr
    rcases lt_or_eq_of_le (by omega : j ≤ q+d) with l|l
    · obtain ⟨h,y⟩ := OY.interval o (.inr (show A.BelowCol q (q+d) from ⟨_,e⟩)) t l.le
      exact ⟨h,((pre.restrict (Nat.le_succ _)).trans p.down_same l).mp y⟩
    rw [l]; exact ⟨_,p.bit⟩
  obtain ⟨s,k⟩ := star_compare w o v pre
  have strict := fun l => body_strict s b x (parents_lt s (star_strict w v pre l))
  refine ⟨?_,strict⟩
  rcases lt_or_eq_of_le (by omega : j ≤ q+d) with l|l
  · exact (strict l).le
  exact body_weak s b x k (by rw [v.width];omega)

theorem window_of_first (w : FirstFrom C base q d j) (o : C.Ordered) (s : SlotMax C (q+d) q h)
    {p : A.Peak (q+d) H q} (v : Virtual p B) (t : C.Same p.down (q+d+1)) (ob : B.Ordered) :
    Window A B q d h := by
  have e := t.trans v.start.symm
  have r := w.last o
  have l := r.earlier
  refine ⟨ob,⟨l,?_,?_⟩,⟨(e (Nat.lt_succ_self _)).mp s.bit,fun ⦃_⦄ y => s.high ((e (Nat.lt_succ_self _)).mpr y)⟩,
    p.down_same.symm.trans (v.start.symm.restrict (Nat.le_succ _)),
    ⟨H,p,((Raised.address p t).mp s.bit).2⟩,?_⟩
  · intro k i y
    exact (e (Nat.lt_succ_self _)).symm.trans ((r.eq y).trans (e (Nat.lt_succ_of_lt l)))
  · intro i u y f
    exact r.last u y (fun ⦃_ _⦄ k => (e (Nat.lt_succ_self _)).trans
      ((f k).trans (e (Nat.lt_succ_of_lt y)).symm))
  · simpa only [Nat.add_sub_cancel_left] using v.packed

variable (first : FirstFrom (code word) base q d j) (top : SlotMax (code word) (q+d) q g)
    (fee : secondRow < g) (head : word.val.take 3 = [1,2,4]) (use : publicAt (code word) q)
include first top fee head use

theorem actual_trial : ∃ (u v : Expr) (n : ℕ), ActualTrial word u v q d j g n := by
  obtain ⟨u,n,a,e,l,H,p,t⟩ := raise_word first
  obtain ⟨V,k,m⟩ := p.virtual_exists
  obtain ⟨v,rfl⟩ := (m (code_order u)).represent
  have w := window_of_first first (code_order word) top k t (code_order v)
  have b : (code v).n = q+d+d+1 := by simpa only [Nat.add_sub_cancel_left] using k.width
  have c : (code u).n = q+d+1 := by
    have o := Table.bound top.bit
    rw [code_n] at o ⊢
    change q+d < word.val.length at o
    change u.val.length = _
    rw [e,List.length_append,List.length_singleton,List.length_take];omega
  obtain ⟨y,z⟩ := target_payment first (code_order _) k t top.bit
  obtain ⟨high,q0⟩ := (relative head).at_public (code_order _) top.bit fee
  have l2 := q0.trans_lt w.last.earlier
  have same := (t.restrict (Nat.le_succ _)).trans p.down_same
  have su := (relative head).same same l2
  have here : publicAt (code u) q := use.imp_right (fun i => (same w.last.earlier).mp i)
  exact ⟨u,v,n,a,e,l,l.copy w.slide (by omega),c,b,w,⟨H,p,k,t⟩,same,su,su.same w.same l2,here,
    path_gap_pos w su q0 here high,position_root w,source_payment p t top.bit,y,z⟩

end R5Z.Fee.Pieces.Forest.Relative
