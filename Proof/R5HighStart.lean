import R5TriProbePath
import R4SpliceRows

/-! 普通初图。截短末头后，以首空列为供体，复制含 n 个顶字的壳 n 份。 -/
set_option autoImplicit false
namespace R5HighStart
open TBMS.Native TBMSY.BTBMS.NER WeakE WeakE.Cover KCheck.UnderK.Second
open LetterHeight (Row physical survivors)
open R5TriProbe (A)

abbrev topLetter (d : ℕ) : Letter := ↑(toLex (d,(⊤ : WithTop ℕ)))

def heads (d n i : ℕ) : Row := List.replicate n (i,topLetter d)

def control (d n : ℕ) := one.snoc ((physical 1 (heads d n 0)).snoc 1 .nil)

def initial (d n : ℕ) : Expr :=
  Expr.ofColumns (one.columns ++ R4Splice.copies 0 1 (heads d n 0)
    (survivors [] (heads d n 0)) [] 0 n)

theorem encoded (d m : ℕ) : R4Validity.enc (A (d+1) m) = LetterHeight.stars d m := by
  rw [R5TriProbe.code_A, LetterHeight.stars]
  apply congrArg (Expr.snoc one)
  apply Raw.column_eq
  rw [TBMS.Floor.refine_entries, LetterHeight.entries_physical, List.map_replicate,
    List.map_replicate, LetterHeight.entry, LetterHeight.star]
  rfl

theorem trim (d n : ℕ) : Raw.walk (R4Validity.enc (A (d+1) (n+1)))
    (List.replicate (d+1) 0) = some (control d n) := by
  rw [encoded, LetterHeight.stars, List.replicate_succ', LetterBridge.physical_snoc,
    LetterBridge.height_eq, LetterHeight.star]
  exact (Trim.Cut.inside one (physical 1 (heads d n 0)) 1 (LetterHeight.cut_pile 1 (d+1))).walk

theorem copy (d n : ℕ) : Raw.fs (control d n) n = some (initial d n) := by
  apply LetterHeight.fs_blocks (b := one) (c := 0) (L := 1) (s := []) (q := heads d n 0)
    [] [] rfl rfl rfl (by simp [LetterHeight.Good])
  intro h hh
  rw [List.eq_of_mem_replicate hh]
  exact Or.inl rfl

theorem address (d n : ℕ) : Raw.walk (R4Validity.enc (A (d+1) (n+1)))
    (List.replicate (d+1) 0 ++ [n]) = some (initial d n) := by
  apply appendWalk (trim d n)
  exact Trim.start (by simp [control]) (copy d n) rfl

theorem path (d n : ℕ) : Relation.TransGen Raw.Step (initial d n)
    (R4Validity.enc (A (d+1) (n+1))) :=
  .head' ⟨by simp [control],n,copy d n⟩ (Raw.walk_path (trim d n))

private theorem below {x : Expr} {y : Segment} (p : Relation.ReflTransGen Raw.Step x y.val) :
    Raw.Generated x ∧ (ExprLt x E ∨ x = E) := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact y.property
  | head st _ ih =>
    obtain ⟨⟨j,h⟩,u⟩ := ih
    refine ⟨⟨j,h.head st⟩,.inl ?_⟩
    obtain ⟨ne,k,e⟩ := st
    have l := R4Validity.fs_lt ⟨j,h⟩ ne e
    rcases u with u|u
    · exact _root_.trans l u
    · exact u ▸ l

def point (d n : ℕ) : Segment := by
  refine ⟨initial d n, below (y := layer (d+1)) ((path d n).to_reflTransGen.trans ?_)⟩
  rw [encoded]
  exact Raw.walk_path (LetterHeight.split_star (Nat.lt_succ_self d) (Nat.succ_pos n))

theorem width (d n : ℕ) : (point d n).val.columns.length = n+1 := by
  change (initial d n).columns.length = _
  rw [initial, TBMSY.Band.list_columns, List.length_append,
    R4Splice.copies_length (by rfl), Nat.mul_one, Nat.add_comm]
  rfl

theorem first_empty (d n : ℕ) : (point d n).val.columns[0]? = some .nil := by
  change (initial d n).columns[0]? = _
  rw [initial, TBMSY.Band.list_columns]
  rfl

/-- 第 i 份的全部直接父为 i，星标随列搬运后保持不变。 -/
theorem column (d n i : ℕ) (hi : i < n) :
    (point d n).val.columns[i+1]? = some (physical (i+1) (heads d n i)) := by
  have atCopy := R4Splice.seam_get (base := one) (out := initial d n) (x := 1) (c := 0)
    (L := 1) (body := []) (s := []) (Q := heads d n 0) rfl rfl rfl hi (TBMSY.Band.list_columns _)
  have seam : R4Splice.seam 0 i [] (heads d n 0) = heads d n i := by
    rw [R4Splice.seam, survivors, List.drop_nil, List.append_nil, heads, List.map_replicate]
    simp [LetterHeight.shift, bump, heads, topLetter, LetterHeight.move]
  rw [Nat.mul_one, Nat.add_comm 1, seam] at atCopy
  exact atCopy

theorem reads (d n i : ℕ) : Reads (i+1) (physical (i+1) (heads d n i))
    (List.replicate n (topLetter d)) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [heads, List.replicate_succ', LetterBridge.physical_snoc, List.replicate_succ']
    exact .add ih (Nat.lt_succ_self i) (fun _ => rfl) (Or.inl rfl)

theorem shape (d n : ℕ) : Shape (point d n) := by
  intro i c e
  cases i with
  | zero =>
    rw [first_empty] at e
    obtain rfl := Option.some.inj e
    exact ⟨⟨[],.nil⟩,fun h => (Nat.lt_irrefl _ h).elim⟩
  | succ i =>
    have hi := (List.getElem?_eq_some_iff.mp e).choose
    rw [width, Nat.succ_lt_succ_iff] at hi
    rw [column d n i hi] at e
    obtain rfl := Option.some.inj e
    exact ⟨⟨_,reads d n i⟩,fun _ => R4Splice.physical_ne _ (by simp [heads,show n ≠ 0 by omega])⟩

theorem last_head (d n i : ℕ) (hi : i < n) :
    Head (point d n) (i+1) i (List.replicate n (topLetter d)) := by
  cases n with
  | zero => omega
  | succ n =>
    have e := column d (n+1) i hi
    rw [heads, List.replicate_succ', LetterBridge.physical_snoc] at e
    refine ⟨Nat.lt_succ_self i,_,_,_,topLetter d,e,reads d n i,Or.inl rfl,List.prefix_refl _,?_⟩
    rw [← List.replicate_succ', WordPrice.ν_of_desc (List.pairwise_replicate.mpr (.inr le_rfl))]

theorem start (d n : ℕ) : ∃ X : Segment,
    Relation.TransGen Raw.Step X.val (R4Validity.enc (R5TriProbe.A (d+1) (n+1))) ∧
    Shape X ∧ X.val.columns.length = n+1 ∧
    ∀ i : ℕ, i < n → Head X (i+1) i (List.replicate n (topLetter d)) :=
  ⟨point d n,path d n,shape d n,width d n,last_head d n⟩

end R5HighStart
