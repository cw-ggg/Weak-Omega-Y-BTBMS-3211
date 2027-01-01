import R5ZFeeRelativeCert
import R5ZChainClip
/-! 由表格和有限权表核查原始整数。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Fee.Pieces.Forest.Relative.Cert
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5ZChain (Law pieces pieces_iff fee)
noncomputable section
variable {A : Table} {G : Grid} {n i x j d r : ℕ} {h g H : Addr}

variable {W : Cell → ℕ} {s : Expr}

def weightCheck (G : Grid) (W : Cell → ℕ) (j : ℕ) :=
  (G j).all fun p => decide (W p = 1 + (((G p.2).filter (fun a => decide (p.1 < a.1))).map W).sum)

theorem cells_eq (b : A.bit = bit G) (j : ℕ) :
    pieces (col A j) = (G j).toFinset := by
  ext ⟨h,i⟩
  rw [pieces_iff (A.fits _),List.mem_toFinset,col,b];rfl


theorem digit_eq (b : (code s).bit = bit G) (l : len s = n)
    (c : ∀ j < n, weightCheck G W j = true ∧ (G j).Nodup) (t : x < n) (a : 0 < x) :
    s.val[x]? = some ((List.map W (G x)).sum + 1) := by
  obtain ⟨P,p⟩ := R5ZChain.supply (code s) n
  have w : ∀ j < n, ∀ z ∈ G j, P z = W z := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rintro y ⟨g,i⟩ e
      have i0 : i < j := Table.lt (A:=code s) (h:=g) (i:=i) (j:=j) (by rw [b];exact e)
      have u := i0.trans y
      have r := (c j y).1
      rw [weightCheck,List.all_eq_true] at r
      have v := of_decide_eq_true (r _ e)
      have m : ((G i).filter (fun z => decide (g < z.1))).toFinset =
          (G i).toFinset.filter (fun z => g < z.1) := by ext; simp
      rw [p u g,cells_eq b,← m,List.sum_toFinset P ((c _ u).2.filter _)]
      rw [List.map_congr_left (f:=P) (g:=W) (fun z h => ih i i0 u _ (List.mem_filter.mp h).1)]
      exact v.symm
  have q : x < len s := t.trans_eq l.symm
  have eq := R5ZChain.actual_fee a q (List.getElem?_eq_getElem q) p t.le
  rw [fee,cells_eq b,List.sum_toFinset _ (c _ t).2,List.map_congr_left (w _ t)] at eq
  rw [List.getElem?_eq_getElem q,eq]

theorem digits (b : (code s).bit = bit G) (l : len s = n)
    (c : ∀ j < n, weightCheck G W j = true ∧ (G j).Nodup) (a : G 0 = []) :
    s.val = (List.range n).map (fun x => (List.map W (G x)).sum + 1) := by
  refine List.ext_getElem (by rw [List.length_map,List.length_range];exact l) ?_
  intro i b0 _
  rw [List.getElem_map,List.getElem_range]
  rcases Nat.eq_zero_or_pos i with rfl|v
  · rw [a]
    rcases s with ⟨_,rfl|⟨t,rfl,_⟩⟩
    · contradiction
    rfl
  have h := digit_eq b l c (lt_of_lt_of_eq b0 l) v
  rw [List.getElem?_eq_getElem b0] at h
  exact Option.some.inj h

def recFlag (G : Grid) (j : ℕ) (p : Cell) := (G j).all fun z =>
    decide ((p.2 = z.2 → z.1 ≤ p.1) ∧ (p.2 < z.2 → z.1 < p.1))

def symbol (G : Grid) (j : ℕ) : Symbol :=
  ((G j).filter (recFlag G j)).map (fun z => entry z.2 z.1)

theorem record (b : A.bit = bit G) (j : ℕ) (t : (symbol G j).Pairwise (· > ·)) :
    records A j = symbol G j := by
  apply (Outer.sorted _ _).eq_of_mem_iff t
  intro a
  obtain ⟨⟨i,h⟩,rfl⟩ := toLex.surjective a
  rw [has,symbol,List.mem_map]
  constructor
  · intro z
    refine ⟨(h,i),List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
    · rw [← show bit G = A.bit from b.symm] at z
      exact z.bit
    rw [recFlag,List.all_eq_true]
    rintro ⟨g,k⟩ t
    have u : A g k j := by rw [b];exact t
    exact decide_eq_true ⟨fun e => z.top (by change i = k at e;subst k;exact u),fun l => z.later l u⟩
  rintro ⟨⟨g,k⟩,t,e⟩
  change toLex (k,g) = toLex (i,h) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (toLex.injective e)
  rw [List.mem_filter,recFlag,List.all_eq_true] at t
  rw [b]
  exact ⟨t.1,fun ⦃a⦄ y => (of_decide_eq_true (t.2 (a,k) y)).1 rfl,
    fun ⦃i a⦄ l y => (of_decide_eq_true (t.2 (a,i) y)).2 l⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Cert
