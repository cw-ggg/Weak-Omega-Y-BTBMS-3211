import R5WKeysPaint
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WKeys
open R5WInternal R5WCode TBMS.Native Encodable Denumerable OneY.PairPTO.ACA
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
  {m : ℕ} (D : Decoder m) {f g : Raw.Func}

open R5WMixed

def Tail (x i : N) := (i < len R (tail R x) ↔ R.S i < len R x) ∧
  (i < len R (tail R x) → get R (tail R x) i = get R x (R.S i))

theorem tail_pr : R5WInternal.Reads (fun B => Tail B) := by
  intro _ _ u j
  have p := (show Raw.PR tail from compute_pr _ _).comp u
  have h := j.lt (len_pr p)
  exact (h.iff (j.succ.lt (len_pr u))).and (h.imp ((get_pr p j).eq (get_pr u j.succ)))

theorem ofEntries (l : List Entry) : (Column.ofEntries l).entries = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    simp only [Column.ofEntries,List.foldl_append,List.foldl_cons,List.foldl_nil,Column.entries] at *
    rw [ih]

theorem tail_std (x i : ℕ) : Tail StdM x i := by
  obtain ⟨c,rfl⟩ : ∃ c : Column, encode c = x := ⟨_,encode_ofNat _⟩
  simp only [Tail,tail,compute_std,ofNat_encode,len_col,ofEntries,List.length_tail,show StdM.S = Nat.succ from rfl]
  refine ⟨by omega,fun h => ?_⟩
  have l : i < (Column.ofEntries c.entries.tail).entries.length := by rw [ofEntries,List.length_tail]; exact h
  rw [get_col _ i l,get_col c _ (by omega)]; simp only [ofEntries,List.getElem_tail]

def Rule (x y : N) := Flat R D x y ∧ Rename R x y ∧ Tail R x y ∧
  (x = R.zero ↔ len R (expr R x) = R.zero) ∧
  (x ≤ y ↔ R5WHistory.diff R (R.pair x y) = R.zero)

theorem rule_pr : R5WInternal.Reads (fun B => Rule B D) := by
  intro _ _ x y
  have p := (show Raw.PR expr from compute_pr _ _).comp x
  have v := ((y.lt x).neg.iff ((R5WHistory.diff_pr.comp (x.pair y)).eq Raw.PR.zero))
  refine ((flat_pr D x y).and ((rename_pr x y).and ((tail_pr x y).and
    (((x.eq Raw.PR.zero).iff ((len_pr p).eq Raw.PR.zero)).and v)))).of_iff ?_
  intro M _ _ V B z
  simp only [Rule,not_lt]

theorem rule_std (x y : ℕ) : Rule StdM D x y := by
  refine ⟨flat_std D _ _,rename_std _ _,tail_std _ _,?_,by rw [R5WHistory.diff_std];exact Nat.sub_eq_zero_iff_le.symm⟩
  obtain ⟨e,rfl⟩ : ∃ e : Expr, encode e = x := ⟨_,encode_ofNat _⟩
  rw [expr,compute_std,ofNat_encode,len_std,spool_cells,List.length_map,traverse_eq]
  cases e with
  | nil => exact iff_of_true rfl rfl
  | snoc p c =>
    have v : encode (p.snoc c) ≠ 0 := Nat.succ_ne_zero _
    simp [v,Expr.columns,show StdM.zero = 0 from rfl]

def Guard (u : N) := ∀ z ≤ u, Rule R D (R.left z) (R.right z)

theorem guard_pr : Raw.PRPred (fun B u => Guard B D u) := by
  refine ((rule_pr D Raw.PR.id.right.left Raw.PR.id.right.right).allBound Raw.PR.id.succ).of_iff ?_
  intro M _ _ V B z
  simp only [Guard,B.right_pair,B.s,B.M.lt_next_iff]

def audit : R5WHistory.Extra m where
  check B := Guard B D
  pr := guard_pr D
  std _ _ _ _ := rule_std D _ _

def Sound := ∀ x y, Rule R D x y

open OmegaY.PTO.Gap Thin Reduct HeadClock R5WDescent OneY.PairPTO.ACA.Second
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} [LinearOrder (Num V)] [Zero (Num V)]
  (M : RawModel (Tests V)) {d : Num V → Num V}

theorem sound (names : BareRun.Named H) (ad : Admissible H (OldInduction.old H ∘ d))
    (fall : ∀ i j, i < j → Earlier M (d j) (d i)) (ok : ∀ n, (audit D).check M (d n)) : Sound M D := by
  intro x y
  obtain ⟨n,l⟩ := R5WMixedRows.unbounded M names ad fall (M.pair x y)
  have q := ok n _ l
  rw [M.left_pair,M.right_pair] at q
  exact q
end
end R5WKeys
