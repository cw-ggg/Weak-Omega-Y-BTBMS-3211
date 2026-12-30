import R5SeriesFigureAnyFan

/-! 一列的第二父号降到底后，还能先删第二头，再展开第一头。 -/
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace R5Series.Figure.All
open R5PointAnchor (code child bare)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Grid (dbl)
open Digit (parent parent_eq)
open BTBMS (Forest)
variable {K j i N n m r : ℕ} {p q : Data} {z : Cut}

def lower (p : Data) (i : ℕ) := if 0 < top p i then cut p (i+1) else erase p i

def change (N i : ℕ) (p : Data) := cut (next (lower p i) (N-i)) N

def shift (N i : ℕ) (x : Forest) : Forest :=
  let y := if 0 < parent x i then Project.cutB x (i+1) else dropB x i
  Project.cutB ((BTBMS.expand y (N-i)).getD .empty) N

theorem shift_eq (p : Data) (N i : ℕ) : shift N i p.2 = (change N i p).2 := by
  rw [shift,change,lower,parent_eq];split <;> rfl

structure Here (K N i : ℕ) (p : Data) : Prop where
  good : Good K p
  len : width p = N
  pos : 3 ≤ i
  under : i < N

namespace Here

theorem fields (w : Here K N i p) :
    first p.2 i < i ∧ Public (first p.2 i) ∧ Public (top p i) ∧ top p i ≤ first p.2 i ∧
      (cols p)[i]? = some (dbl (first p.2 i) (top p i)) :=
  column w.good (by have := w.pos;omega) (w.under.trans_eq w.len.symm)

theorem front (w : Here K N i p) : (cols p).take i = (cols (lower p i)).take i := by
  have u : i < (cols p).length := w.under.trans_eq w.len.symm
  rw [lower];split
  · rw [cols_cut,List.take_take,min_eq_left (Nat.le_succ _)]
  rw [erase_cols,List.take_append_of_le_length (by rw [List.length_take];omega),List.take_take,min_self]

theorem width (w : Here K N i p) : Figure.width (lower p i) = i+1 := by
  have u := w.under.trans_eq w.len.symm
  rw [lower];split
  · rw [width_cut,min_eq_left (by omega)]
  change i < (cols p).length at u
  rw [Figure.width,erase_cols,List.length_append,List.length_take,min_eq_left u.le];rfl

theorem strip (w : Here K N i p) (h : 0 < first p.2 i) (z : top p i = 0) :
    Bare K i (first p.2 i) (lower p i) := by
  obtain ⟨_,a,_,_,e⟩ := w.fields
  have l := w.pos
  have u := w.under.trans_eq w.len.symm
  rw [z] at e
  have q := (w.good.pre (by omega : 3 ≤ i+1))
  have t : erase (cut p (i+1)) i = erase p i := by
    have e' : first (cut p (i+1)).2 i = first p.2 i :=
      (left_dbl (p:=cut p (i+1)) (by rw [cols_cut,List.getElem?_take_of_lt (Nat.lt_succ_self i),e]))
    apply Prod.ext
    · change (p.1.take (i+1+2)).take (i+2) ++ [Affine.num (p.1.take (i+1+2)) (i+2)-1] = _
      rw [List.take_take,min_eq_left (by omega),Affine.num_take _ (by omega)];rfl
    change dropB (cut p (i+1)).2 i = _
    rw [dropB,e',cut,BTBMS.Tree.cols,List.take_take,min_eq_left (by omega)];rfl
  rw [lower,if_neg (by omega),← t]
  apply All.strip q (by rw [width_cut];omega) l (a.resolve_left h.ne')
  rw [cols_cut,List.getElem?_take_of_lt (Nat.lt_succ_self _),e]

theorem fan (w : Here K N i p) (h : 0 < first p.2 i) : Fan K i (lower p i) := by
  by_cases z : 0 < top p i
  · have l := w.pos
    have u := w.under.trans_eq w.len.symm
    rw [lower,if_pos z]
    exact upper (w.good.pre (by omega)) (by rw [width_cut];omega) l
      (by rw [top_cut _ (Nat.lt_succ_self _)];exact z)
  exact (w.strip h (by omega)).fan

theorem middle (w : Here K N i p) : (lower p i).2 ≤ (cut p (i+1)).2 := by
  have u : i < (cols p).length := w.under.trans_eq w.len.symm
  by_cases z : 0 < top p i
  · rw [lower,if_pos z]
  apply le_of_lt
  apply (prior_iff _ _).mp
  refine before (i:=i) (a:=bare (first p.2 i+1)) (b:=dbl (first p.2 i) (top p i)) ?_ ?_ ?_ ?_
  · rw [← w.front,cols_cut,List.take_take,min_eq_left (Nat.le_succ _)]
  · rw [lower,if_neg z,erase_cols,List.getElem?_append_right (by rw [List.length_take];omega),
      List.length_take,min_eq_left u.le,Nat.sub_self];rfl
  · rw [cols_cut,List.getElem?_take_of_lt (Nat.lt_succ_self _)];exact w.fields.2.2.2.2
  simp [TBMS.Native.columnCmp,TBMS.Native.column_comparators,Grid.dbl,bare,TBMS.Native.Column.entries,
    TBMS.Native.lexRun,TBMS.Native.entryCmp,(TBMS.Native.cmp_eq_iff _ _).mpr rfl]

end Here

theorem smaller (p : Data) (n : ℕ) : (cut p n).2 ≤ p.2 := by
  rcases le_or_gt (width p) n with h|h
  · exact (full p h).le
  apply le_of_lt
  apply (prior_iff _ _).mp
  change n < (cols p).length at h
  rw [cols_cut]
  have e : (cols p).take n = (cols p).take n ++ [] := (List.append_nil _).symm
  exact (show prior _ _ by
    conv => lhs; rw [e]
    conv => rhs; rw [← List.take_append_drop n (cols p)]
    apply prior.prepend
    rw [List.drop_eq_getElem_cons h];rfl)

theorem Fan.less (f : Fan K i p) (w : width p = i+1) (n : ℕ) : (next p n).2 < p.2 := by
  obtain ⟨y,x,rfl⟩ := f.real
  change (code x).columns.length = i+1 at w
  rw [raw_next]
  exact (Nest.rank_lt x _).mp (R5PointAnchor.smaller (by intro a;rw [a] at w;cases w) n)

theorem Here.next (w : Here K N i p) (h : 0 < first p.2 i) :
    Here K N i (change N i p) ∧ (cols (change N i p)).take i = (cols p).take i ∧
      (change N i p).2 < (cut p (i+1)).2 := by
  have f := w.fan h
  have a := f.long (N-i)
  have l := w.pos
  have u := w.under
  have g := f.good (N-i)
  have t := f.pre (N-i)
  have e : (lower p i).1.take (i+2) = p.1.take (i+2) := by
    rw [lower];split
    · simp [cut,List.take_take]
    rw [erase,List.take_append_of_le_length]
    · rw [List.take_take,min_self]
    rw [List.length_take,w.good.len,w.len];omega
  rw [change]
  refine ⟨⟨g.pre (by omega),by rw [width_cut];omega,l,u⟩,?_,
    ((smaller _ _).trans_lt (f.less w.width _)).trans_le w.middle⟩
  rw [← cols_cut,cut_cut _ u.le,← cols_cut]
  exact congrArg cols ((g.pre l).of_word (w.good.pre l) (t.trans e))

end R5Series.Figure.All
