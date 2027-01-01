import R5ZFeeTreeSquare
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Series.Figure.Affine (num)
open R5Z.Letter.SupportY
noncomputable section
variable {s t : Expr} {A : Table} {x y k i j d : ℕ}
open R5ZStableEntryY
variable {q L n : ℕ} {g : Addr}

theorem adjacent (c : ¬ TreeOrder (code s)) : ∃ x L i, 2 ≤ x ∧ endpoint (code s) x = x+L ∧
    col (code s) x = col (code s) (x+L) ∧ (code s).BelowCol (x+L) (i+L) ∧ (code s).Over x L i := by
  by_contra! v
  apply c
  apply criterion.mpr
  intro x l z _ b eq
  have e := at_stop z b eq
  obtain ⟨D,w⟩ := Nat.exists_eq_add_of_le (inside z).1.le
  have y := (inside z).1
  change endpoint (code s) x < len s at b
  change tree s (endpoint (code s) x) ≤ tree s x
  rw [w] at e b y ⊢
  by_contra! k
  obtain ⟨i,t,r⟩ := witness e (by omega) (by omega) b k
  exact v _ _ _ l w e t r

theorem place (o : A.Ordered) (f : FirstFrom A 2 q d j) (b : A g q (q+d)) (p : publicAt A q)
    (l : 2 ≤ x) (e : col A x = col A (x+L)) (a : A.BelowCol (x+L) (i+L)) (r : A.Over x L i)
    (h : i+L ≤ j+d) : 2 < x ∧ x+(j+d) ≤ q+q ∧ x+L ≤ q ∧ i ≤ x+L ∧ d < L ∧ i+L = j+d := by
  have eq := le_antisymm h (f.time l r)
  have a0 := a.left
  have d0 := f.short l r eq
  have m := f.within o
  have y : x+L ≤ q := by
    by_contra! u
    rcases le_or_gt (x+L) (q+d) with t|t
    · obtain ⟨H,w⟩ := interval o (.inr (show A.BelowCol q (q+d) from ⟨_,b⟩)) u t
      have v : A H q x := by change col A x H q;rw [e];exact w
      have := Table.lt v;omega
    obtain ⟨H,w⟩ := f.all_inside o b t (a0.le.trans h)
    have v : A H (q+d) x := by change col A x H (q+d);rw [e];exact w
    have := Table.lt v;omega
  have u := one_period o e a r
  have z := r.width
  have k : 2 < x := by
    by_contra! s
    obtain rfl : x = 2 := by omega
    have pa := p.resolve_left (by omega)
    obtain ⟨g,v⟩ := interval o (.inr (show A.BelowCol 2 q from ⟨_,pa⟩)) (by omega : 2 < 2+L) y
    have w : A g 2 2 := by change col A 2 g 2;rw [e];exact v
    exact lt_irrefl _ (Table.lt w)
  omega

def narrow (w : List ℕ) (q d X : ℕ) := (List.range' 3 (2*q-X-2)).all fun x =>
  let y := ystop w x
  decide (y ≤ q → x+d < y → x+X ≤ 2*y → X < ystop w y → num w x = num w y → readTree w y ≤ readTree w x)

theorem window (f : FirstFrom (code s) 2 q d j) (b : (code s) g q (q+d)) (p : publicAt (code s) q) :
    Edge (code s) q d (j+d) ↔ narrow (s.val.take (j+d+1)) q d (j+d) = true := by
  rw [edge_iff (code_order _) f b p,through (code_order _),←code_take,narrow,List.all_eq_true]
  simp only [List.mem_range'_1,decide_eq_true_eq]
  let t := OmegaY.Expansion.Dynamics.take s (j+d+1)
  have z := f.over.bound_end.trans_eq (code_n _)
  have l : len t = j+d+1 := by change (s.val.take _).length = _;rw [List.length_take];change min _ (len s) = _;omega
  have u := f.over.start
  constructor
  · intro h x a y k _ _ r
    change ystop t.val x ≤ q at y
    change x+d < ystop t.val x at k
    have m := (@criterion t).mp h (by omega : 2 ≤ x) (by omega)
    rw [end_at (ystop_range (show x < len t by omega))] at m
    change readTree t.val (ystop t.val x) ≤ readTree t.val x
    rw [readTree_eq (by omega),readTree_eq (by omega)]
    exact m (by omega) r
  intro c
  change TreeOrder (code t)
  by_contra! v
  obtain ⟨x,L,i,a,r,e,h,k⟩ := adjacent v
  have m := k.bound_end.trans_eq (code_n _)
  have z0 := h.left
  have t0 : (code t).Same (code s) (j+d+1) := by unfold t;rw [code_take];exact take_same _ _
  have eq : col (code s) x = col (code s) (x+L) := by
    rw [← t0.colEq (by omega : x < j+d+1),← t0.colEq (by omega : x+L < j+d+1),e]
  have v' : (code s).BelowCol (x+L) (i+L) := ⟨_,(t0 (by omega : i+L < j+d+1)).mp h.choose_spec⟩
  obtain ⟨z1,z2,z3,z4,z5,z6⟩ := place (code_order _) f b p a eq v' (k.change (t0.symm.restrict (by omega))) (by omega)
  have w := c x (by omega)
  change ystop t.val x ≤ q → x+d < ystop t.val x → x+(j+d) ≤ 2*ystop t.val x →
    j+d < ystop t.val (ystop t.val x) → num t.val x = num t.val (ystop t.val x) →
    readTree t.val (ystop t.val x) ≤ readTree t.val x at w
  have left := ystop_range (by omega : x < len t)
  have right := ystop_range (by omega : x+L < len t)
  rw [←end_at left,r,readTree_eq (by omega),readTree_eq (by omega)] at w
  have y := ((right.span _).mp h).2
  exact (grows e (by omega) h k).not_ge (w z3 (by omega) (by omega) (by omega) (equal_root e (by omega) (by omega)))

theorem window_review (head : s.val.take 3 = [1,2,4]) (f : FirstFrom (code s) 2 q d j)
    (top : SlotMax (code s) (q+d) q g) (fee : secondRow < g) (p : publicAt (code s) q) :
    Review s q d j g ↔ narrow (s.val.take (j+d+1)) q d (j+d) = true ∧ lateScan s.val (j+d) = true := by
  rw [← window f top.bit p]
  constructor
  · intro r
    exact ⟨r.2.1,(suffix_scan f top.bit p r.2.1).mp r.2.2.1⟩
  rintro ⟨e,l⟩
  exact review head f top fee p (scan_iff.mpr ((Boundary.split (code_order _) f top.bit p).mpr
    ⟨e,(suffix_scan f top.bit p e).mpr l⟩))
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
