import R5ZFeeRelativeGrid
/-! 接上 8,20。位置 10 首次越界，升一左表仍有同一非登记障碍。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Fee.Pieces.Forest.Relative.Cert
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5ZChain (Law pieces pieces_iff fee)
noncomputable section
variable {A : Table} {G : Grid} {n i x j d r : ℕ} {h g H : Addr}

def extGrid : Grid := fun j =>
  let r := (publicRow,2) :: low 2 ++ base
  if j = 9 then r else if j = 10 then
    [(single 9 4,9),(single 9 3,9)] ++ free 9 ++ [(publicRow,9)] ++ low 9 ++ r
  else table true j

def extWt (z : Cell) : ℕ := if z.2 = 9 then
    (if z.1 = ground then 4 else if z.1 = secondRow then 2 else 1) else wt true z

theorem ext_grid : ∃ s : Expr, s.val = full true ++ [8,20] ∧ (code s).bit = bit extGrid ∧
    ∀ j < 11, records (code s) j = symbol extGrid j := by
  have v : ∀ j, test extGrid 11 j := by
    intro j
    by_cases h : j < 11
    · have a : (List.range 11).all (test extGrid 11) := by decide +kernel
      exact List.all_eq_true.mp a _ (List.mem_range.mpr h)
    have r : extGrid j = [] := by
      simp only [extGrid,if_neg (show j ≠ 9 by omega),if_neg (show j ≠ 10 by omega)]
      rw [table,List.getElem?_eq_none (by change 9 ≤ j;omega)];rfl
    simp [test,domTest,r]
  have a : ∀ j ∈ List.range 11, weightCheck extGrid extWt j = true ∧ (extGrid j).Nodup := by decide +kernel
  have k : ∀ j ∈ List.range 11, (symbol extGrid j).Pairwise (· > ·) := by decide +kernel
  obtain ⟨A,b,l,o⟩ := verified v
  obtain ⟨s,rfl⟩ := o.represent
  refine ⟨s,?_,b,fun j t => record b j (k _ (List.mem_range.mpr t))⟩
  rw [digits b ((code_n _).symm.trans l) (W:=extWt) (by simpa using a) rfl]
  decide +kernel

local instance : DecidableEq Addr := fun a b => LinearOrder.toDecidableEq a b
def aside (G : Grid) (n b r w : ℕ) := (List.range n).all fun q => (List.range n).all fun d =>
  if b ≤ q ∧ 0 < d ∧ q+d < n ∧ ret G q (q+d) then
    decide (q = r ∧ d = w) || decide (rest G n (q+d) < (rest G n q).map (List.map (moved q d))) else true
theorem unique_over (b : A.bit = bit G) (l : A.n = n) (o : A.Ordered)
    (rec : ∀ j < n, records A j = symbol G j) {u v : ℕ} (a : aside G n r u v)
    (z : r ≤ i) (h : A.Over i d j) : i = u ∧ d = v := by
  have tail (q) : after A q = rest G n q := by
    rw [after,l,rest]
    refine List.map_congr_left fun j t => rec _ ?_
    have := List.mem_range'_1.mp t;omega
  obtain ⟨w,t⟩ := over_root h
  have y : ret G i (i+d) := by
    rw [ret,List.all_eq_true]
    rintro ⟨g,k⟩ _
    apply decide_eq_true
    intro y
    have f := w (h:=g) y
    rw [b] at f;exact f
  rw [aside,List.all_eq_true] at a
  have k := a i (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at k
  have p := k d (List.mem_range.mpr (by omega))
  rw [if_pos ⟨z,h.width,by omega,y⟩,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at p
  exact p.resolve_right fun e => (Outer.anchor o w h.width t).mpr (by rw [forecast,tail,tail];exact e) j h

theorem first_ext (b : A.bit = bit extGrid) (l : A.n = 11) (o : A.Ordered)
    (rec : ∀ j < 11, records A j = symbol extGrid j) :
    FirstFrom A 2 2 7 3 ∧ SlotMax A (2+7) 2 publicRow := by
  have z : ∀ ⦃i d j⦄, 2 ≤ i → A.Over i d j → i = 2 ∧ d = 7 := fun ⦃_ _ _⦄ => unique_over b l o rec (show aside extGrid 11 2 2 7 by decide +kernel)
  have u : A.Return 2 (2+7) := by
    intro g i t
    rw [b];unfold bit
    have k : ret extGrid 2 (2+7) := by decide +kernel
    rw [ret,List.all_eq_true] at k
    exact ⟨fun a => (of_decide_eq_true (k (g,i) (List.mem_append.mpr (.inl a))) t).mp a,
      fun a => (of_decide_eq_true (k (g,i) (List.mem_append.mpr (.inr a))) t).mpr a⟩
  have y : A.Over 2 7 3 := by
    refine (Outer.over_iff o u (by decide)).mpr ⟨by decide,by omega,by intros;omega,?_⟩
    rw [rec _ (by decide),rec _ (by decide)];decide +kernel
  refine ⟨⟨le_rfl,y,?_,?_,?_⟩,?_⟩
  · intro a d j t e;obtain ⟨rfl,rfl⟩ := z t e;have := e.start;omega
  · intro a d j t e _;exact (z t e).2.ge
  · intro a e;exact le_of_not_gt fun t => t.ne (z t.le e).1.symm
  have r : records A (2+7) = [entry 2 publicRow] := by rw [rec _ (by decide)];decide +kernel
  have h : RecAt (col A (2+7)) publicRow 2 := (has (entry 2 publicRow)).mp (by rw [r];simp)
  exact ⟨h.bit,fun ⦃_⦄ a => h.top a⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Cert
