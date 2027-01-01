import R5ZFrontYReturnAnchor
import R5ZFeePositiveExit

/-! §10.4. Take the first failure across all relative roots. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace R5ZFrontYReturn
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.Failure R5Z.Fee R5Z.Outer
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary
open R5Z.Letter.SupportY (larger under_digits)
open R5Series.Figure.Affine (num)
variable {H : Letter.Word} {s : Expr} {A : Table} {x q d i j : ℕ} {g : Addr}

/-- An empty gap forces equality of the complete columns, not just their sections. -/
theorem vacant (v : Loc A q ground) (r : LastReturn A q (q+d)) (o : A.Ordered) (a : ¬ A.BelowCol q (q+d)) :
    col A q = col A (q+d) := by
  apply column_eq
  intro h i
  refine ⟨fun y => (r.eq (Table.lt y)).mpr y,fun y => ?_⟩
  have l : i < q := by
    by_contra! t
    exact a ⟨_,r.bound o v t y (ground_le (Table.valid y))⟩
  exact (r.eq l).mp y

/-- At the end of the period an equal root cannot be passed by another root.
    At all earlier indices there is still a descendant on the source side. -/
theorem twins (f : FirstFrom (code s) 2 q d j) (e : col (code s) q = col (code s) (q+d)) :
    (code s).BelowCol (q+d) (j+d) := by
  have o := code_order s
  have r := f.last o
  have b := (over_root f.over).2
  have h := f.start
  have l := r.earlier
  have v := (f.within o).2
  obtain ⟨z,c⟩ := Tree.step o l b e
  have y := block o (l.trans b)
  have endAt : endpoint (code s) q = q+d := z.eq_or_lt.resolve_right (fun u =>
    r.last y.nonempty u (by intro _ _ _;rw [←e,←c]))
  have g := Tree.equal_root e (by omega) (b.trans_eq (code_n _))
  obtain ⟨pre,lt⟩ := Tree.over_num e (by omega) f.over
  have m (i : ℕ) (a : q < i) (k : i < q+d) : num s.val (q+d) < num s.val i :=
    g.symm.trans_lt (larger ((y.span i).mpr ⟨a,by rwa [endAt]⟩))
  have k := f.over.start
  apply under_digits (by omega) (f.over.bound_end.trans_eq (code_n _))
  intro i a t
  rcases t.eq_or_lt with rfl|t
  · rcases lt_or_eq_of_le (by omega : j ≤ q+d) with u|u
    · exact (m _ k u).trans lt
    exact u ▸ lt
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ i)
  exact (m i (by omega) (by omega)).trans_eq (pre i (by omega) (by omega))

/-- Only the two real subtrees, at most one period. No material past their endpoints. -/
def Bound (A : Table) (q d : ℕ) :=
  (Tree.physical A (q+d)).take d ≤ (moveWord q d (Tree.physical A q)).take d

theorem growth (f : FirstFrom A 2 q d j) (o : A.Ordered) (b : A.BelowCol q (q+d)) :
    (moveWord q d (Tree.physical A q)).take d < (Tree.physical A (q+d)).take d := by
  have l := f.over.start
  have u := (f.within o).2
  have k := (over_root f.over).2
  have a := block o (b.left.trans k)
  have y := block o k
  have i := ((a.span _).mp b).2
  have r := ((y.span _).mp (f.branch o b)).2
  obtain ⟨_,_,pre,lt⟩ := (over_iff o (over_root f.over).1 f.over.width).mp f.over
  unfold Tree.physical moveWord
  rw [←rows_take a.nonempty a.bound,←rows_take y.nonempty y.bound,List.map_take]
  change ((forecast A q d).take _).take d < _
  rw [List.lt_iff_exists]
  refine .inr ⟨j-(q+1),by simp only [List.length_take,forecast_len];omega,
    by simp only [List.length_take,after_len];omega,?_,?_⟩
  · intro n e
    rw [List.getElem_take,List.getElem_take,List.getElem_take,List.getElem_take,expected,Outer.actual]
    exact (pre _ (by omega) (by omega)).symm
  rw [List.getElem_take,List.getElem_take,List.getElem_take,List.getElem_take,expected,Outer.actual,
    Nat.add_sub_of_le l];exact lt

theorem full_bound (b : Tree.physical A (q+d) ≤ moveWord q d (Tree.physical A q)) : Bound A q d :=
  take_mono b d

/-- The only nontrivial alternatives for a first failure. -/
structure Live (A : Table) (q d : ℕ) (g : Addr) : Prop where
  base : 2 ≤ q
  last : LastReturn A q (q+d)
  top : SlotMax A (q+d) q g
  next : A g q (q+1)
  copy : A (g.map (OneY.Normalization.push q d)) (q+d) (q+d+1)
  left : q = 2 ∨ A secondRow 2 q
  right : A secondRow 2 (q+d)

theorem first_live (w : Written s H) (siblings : TreeOrder (code s))
    (f : FirstFrom (code s) 2 q d j) : ∃ g, Live (code s) q d g ∧ ¬ Bound (code s) q d := by
  have o := code_order s
  have r := f.last o
  have l := f.start
  have a := f.over.start
  have b := f.over.bound_end.trans_eq (code_n _)
  have y : (code s).BelowCol q (q+d) := by
    by_contra n
    have e := vacant (Letter.SupportY.base_loc w.input.strong.toThin (by omega)) r o n
    exact (closed_iff o).mpr siblings l e (twins f e) f.over
  obtain ⟨g,p⟩ := slotMax y
  obtain ⟨v,t⟩ := R5ZRenameY.visible (R5ZFrontGate.prepared w.shape) w.eq l f.over
  obtain ⟨h,k⟩ := f.next o p.bit
  exact ⟨g,⟨l,r,p,h,k,l.eq_or_lt.imp Eq.symm (fun u => w.second u v),w.second (l.trans_lt r.earlier) t⟩,
    (growth f o y).not_ge⟩

theorem Live.shared (p : Live A q d g) (l : 2 < q) : publicAt A q ↔ A publicRow 2 (q+d) := by
  rw [publicAt,or_iff_right l.ne'];exact (p.last.eq l).symm

theorem Live.first (p : Live A 2 d g) (l : g ≤ secondRow) : SlotMax A (2+d) 2 secondRow := by
  obtain rfl := le_antisymm l (p.top.high p.right)
  exact p.top

end R5ZFrontYReturn
