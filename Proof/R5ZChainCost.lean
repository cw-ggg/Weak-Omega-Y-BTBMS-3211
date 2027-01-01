import ScaleReturns
import R5ZCheckChain

/-! 以真实峰降一校准任意列的有限权和。以下权与总代价均不依赖返回假设。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
abbrev Bit := Addr × ℕ
abbrev Weight := Bit → ℕ
variable {A B : Table} {x i j r m : ℕ} {h g : Addr} {U V : Column} {W : Weight}

def pieces (U : Column) : Finset Bit :=
  if u : {p : Bit | U p.1 p.2}.Finite then u.toFinset else ∅

theorem pieces_iff (f : Fits A x U) {p : Bit} : p ∈ pieces U ↔ U p.1 p.2 := by
  have u : {p : Bit | U p.1 p.2}.Finite :=
    (f.finite.prod (Set.finite_Iio x)).subset (fun p v => ⟨⟨_,v⟩,(f.shape v).2⟩)
  rw [pieces,dif_pos u,Set.Finite.mem_toFinset];rfl

def fee (W : Weight) (U : Column) := ∑ p ∈ pieces U, W p

def Law (A : Table) (W : Weight) (n : ℕ) := ∀ ⦃i⦄, i < n → ∀ h : Addr,
  W (h,i) = 1 + ∑ p ∈ pieces (col A i) with h < p.1, W p

theorem supply (A : Table) (n : ℕ) : ∃ W, Law A W n := by
  induction n with
  | zero => exact ⟨fun _ => 0,fun ⦃_⦄ l => (Nat.not_lt_zero _ l).elim⟩
  | succ n ih =>
    obtain ⟨W,w⟩ := ih
    let T : Weight := fun p => if p.2 = n then
      1 + ∑ q ∈ pieces (col A n) with p.1 < q.1, W q else W p
    refine ⟨T,?_⟩
    intro i l h
    have eq : ∀ p ∈ (pieces (col A i)).filter (fun p => h < p.1), T p = W p := by
      intro p b
      have s : p.2 < i := Table.lt ((pieces_iff (A.fits i)).mp (Finset.mem_filter.mp b).1)
      exact if_neg (show p.2 ≠ n by omega)
    rw [Finset.sum_congr rfl eq]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|t
    · exact if_pos rfl
    exact (if_neg t.ne).trans (w t h)

theorem Law.same (w : Law A W m) (s : B.Same A x) (l : x ≤ m) : Law B W x := by
  intro i b h; rw [s.colEq b,w (b.trans_le l)]

theorem cost_step (w : Law A W x) (p : A.Peak x h i) :
    fee W (col A x) = fee W (col p.down x) + 1 := by
  let extra := (pieces (col A i)).filter (fun q => h < q.1)
  have bal : insert (h,i) (pieces (col p.down x)) = pieces (col A x) ∪ extra := by
    ext ⟨g,j⟩
    simp only [extra,Finset.mem_insert,Finset.mem_union,Finset.mem_filter,Prod.mk.injEq,
      pieces_iff (A.fits _),pieces_iff (p.down.fits _),col]
    rcases lt_or_ge j i with t|t
    · rw [p.left_iff t]
      rcases le_or_gt g h with b|b
      · rw [Table.branch p.bit t b];have := t.ne;have := b.not_gt;tauto
      have e : ¬ A g j x := fun v => b.not_ge (p.high v).1
      have := t.ne;tauto
    have z : ¬ A g j i := fun v => t.not_gt (Table.lt v)
    rw [p.right_iff t]
    constructor
    · rintro (⟨rfl,rfl⟩|e)
      · exact .inl p.bit
      exact .inl e.1
    rintro (e|⟨e,_⟩)
    · rcases (p.high e).1.eq_or_lt with b|b
      · exact .inl ⟨b,le_antisymm ((p.high e).2 b) t⟩
      exact .inr ⟨e,b⟩
    exact (z e).elim
  have l : (h,i) ∉ pieces (col p.down x) := fun b =>
    lt_irrefl _ ((p.right_iff le_rfl).mp ((pieces_iff (p.down.fits _)).mp b)).2
  have u : Disjoint (pieces (col A x)) extra := by
    rw [Finset.disjoint_left]
    exact fun _ a b => (p.high ((pieces_iff (A.fits _)).mp a)).1.not_gt (Finset.mem_filter.mp b).2
  have e := congrArg (fun q : Finset Bit => q.sum W) bal
  rw [Finset.sum_insert l,Finset.sum_union u,w p.left h] at e
  rw [Nat.add_right_comm] at e
  unfold fee;rw [← Nat.add_right_cancel e,Nat.add_comm 1]

theorem last_fee {s : Expr} (r : 0 < len s) (w : Law (code s) W (len s)) (m : ℕ) :
    fee W (col (code (snoc s r m)) (len s)) = m := by
  induction m with
  | zero =>
    have e : pieces (col (code (snoc s r 0)) (len s)) = ∅ := by
      ext p;rw [pieces_iff ((code _).fits _)];simp only [Finset.notMem_empty,iff_false];exact fun z => snoc_blank r z
    rw [fee,e,Finset.sum_empty]
  | succ m ih =>
    obtain ⟨_,_,p,e⟩ := snoc_down r m
    rw [cost_step (w.same (snoc_pre r _) le_rfl) p,e,ih]

def Ready (A : Table) (x : ℕ) (U : Column) :=
  Fits A x U ∧ ∀ i, i < x → Dom U (col A i) i

theorem digit {s : Expr} {n v : ℕ} (l : 0 < x) (b : x < len s) (e : s.val[x]? = some v)
    (w : Law (code s) W n) (y : x ≤ n) (u : Ready (code s) x U) (f : fee W U + 1 = v) :
    col (code s) x = U := by
  let t := OmegaY.Expansion.Dynamics.take s x
  have et : len t = x := by change (s.val.take x).length = x;rw [List.length_take,min_eq_left b.le]
  have q : (code s).Same (code t) x := by rw [show code t = _ from code_take s x];exact (take_same _ _).symm
  have r : 0 < len t := et.symm ▸ l
  obtain ⟨m,E⟩ := repr_last r ((code s).put x U u.1) (by rw [et];rfl)
    (by rw [et];exact (put_same _).trans q) ((code_order _).put u.1 u.2)
  have g : col (code (snoc t r m)) (len t) = U := by
    rw [← E,et];exact column_eq fun _ _ => put_last _
  have k := last_fee r (w.same (by rw [et];exact q.symm) (by omega)) m
  rw [g] at k
  have a : snoc t r m = OmegaY.Expansion.Dynamics.take s (x+1) := by
    apply Subtype.ext
    change s.val.take x ++ [m+1] = s.val.take (x+1)
    rw [← k,f,List.take_add_one,e];rfl
  rw [a,code_take,et] at g
  exact (take_same (code s) (x+1)).symm.colEq (Nat.lt_succ_self _ ) |>.trans g

end
end R5ZChain
