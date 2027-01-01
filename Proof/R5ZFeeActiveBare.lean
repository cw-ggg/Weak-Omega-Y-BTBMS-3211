import R5ZFeeActiveExit
/-! 原词的两裸消去与公共行出口。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest.Active
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n : ℕ} {h g H : Addr} {T : Symbol}
variable {y z L X : ℕ}
open OY.Projection OY.Physical
variable {α : Type} [LinearOrder α] [OrderBot α] {R : Receipts α} {b : Addr}

theorem Plain.above (t : Plain R A x) : OY.Desc (aboveBare R A x) := by
  rw [aboveBare,t.over_rows,OY.Desc,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ ((rows_asc A x).filter (overRow secondRow))
  intro a c u v h
  have k := payer_antitone (A.fits x) (mem_rows.mp (List.mem_filter.mp u).1)
    (mem_rows.mp (List.mem_filter.mp v).1) (le_of_lt h)
  exact Prod.Lex.le_iff.mpr (k.lt_or_eq.imp_right (fun t => ⟨t,le_rfl⟩))

theorem Plain.bare (s : Anchors A) (o : A.Ordered) (f : Flat A y) (l : x ≤ y)
    (t : Plain R A x) (z : A publicRow 2 x) : ∃ r i, Pays (col A x) secondRow i ∧
    BarePair (pureFee 0) (pureFee 0) r i (total R A x) (aboveBare R A x) := by
  obtain ⟨m,H,p,_⟩ := lastPaid z
  obtain ⟨r,i,e⟩ := s.two o z
  have v : Pays (col A x) ground r := mem_rows.mp (by rw [e];exact List.mem_cons_self)
  have w : Pays (col A x) secondRow i := mem_rows.mp (by rw [e];exact List.mem_cons_of_mem _ List.mem_cons_self)
  have b := bare_bill R p (public_lt.trans_le (p.high z)) e
  rw [f.old _ l,f.old _ l] at b
  refine ⟨_,_,w,b,payer_antitone (A.fits x) v w first_lt.le,?_⟩
  rw [aboveBare,t.over_rows]
  intro a u
  obtain ⟨c,k,rfl⟩ := List.mem_map.mp u
  obtain ⟨d,m⟩ := List.mem_filter.mp k
  exact w.2 (s.supplied o z (mem_rows.mp d).1 (of_decide_eq_true m)).1

theorem bare_exit (s : Anchors A) (o : A.Ordered) (f : First A q d j) (b : Flat A (q+d))
    (v : publicAt A q) (a : A h q (q+d)) (l : secondRow < h) (R : Receipts α) : BareExit R A q d := by
  have z := s.active o v a l
  have t := right_plain o f b a R
  rcases v with rfl|v
  · have empty : earlier 2 (aboveBare R A (2+d)) = [] := by
      rw [aboveBare,t.over_rows];apply List.filter_eq_nil_iff.mpr
      intro e w r
      obtain ⟨c,k,rfl⟩ := List.mem_map.mp w
      obtain ⟨d,m⟩ := List.mem_filter.mp k
      exact (s.at_public o (mem_rows.mp d).1 (of_decide_eq_true m)).2.not_gt (of_decide_eq_true r)
    refine ⟨?_,iff_of_false (s.noDue o a l) ?_,fun _ => empty⟩
    · rw [s.noBare o,empty];rfl
    rw [s.noBare o];exact (nilLe _).not_gt
  have w := simple_exit o b f a R
  obtain ⟨_,_,_,p⟩ := (b.plain R (Table.lt a)).bare s o b (Table.lt a).le v
  obtain ⟨_,_,j0,e⟩ := t.bare s o b le_rfl z
  have late := j0.2 (s.supplied o z a l).1
  have cost := e.late late t.above
  have first := e.early late
  have query := w.query
  have due := w.needs
  rw [tailAt,first,face,cost,p.query] at query
  rw [face,cost,p.whole,(bare_strict _ _).lt_iff_lt] at due
  exact ⟨query,due,fun b => first.symm.trans (w.closed b)⟩

theorem Flat.public (b : Flat A x) (l : y ≤ x) (R : Receipts α) (stop : ℕ → ℕ) :
    published R A stop secondRow y = aboveBare R A y := by
  rw [published]
  cases e : principal A y with
  | none => rfl
  | some z =>
    obtain ⟨m,h⟩ := z
    have p := principal_iff.mp e
    exact (p.positive.ne (b l p.last.paid.1).symm).elim

theorem high_exit (s : Anchors A) (o : A.Ordered) (f : First A q d j) (b : Flat A (q+d))
    (v : publicAt A q) (a : A h q (q+d)) (l : secondRow < h) (R : Receipts α) (stop : ℕ → ℕ) :
    PublicExit R A stop q d := by
  have k := bare_exit s o f b v a l R
  have r := b.public (Table.lt a).le R stop
  have u := b.public le_rfl R stop
  constructor
  · rw [publicRest,publicDue,r,u];exact k.query
  · rw [publicDue,r,u];exact k.needs
  rw [publicRest,u];exact k.closed
end
end R5Z.Fee.Pieces.Forest.Active
