import R4PrefixInner
import LetterBridge

/-! Every atom prefix of a shaped generated expression is reached by actual steps. -/
set_option autoImplicit false
namespace R4Prefix
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second
open WeakE.Cover (Shape Reads Valid Letter)
variable {u i p : Nat} {x y b h : Expr} {P c d : Column} {X : WeakE.Segment}

private theorem AtomPrefix.from_nil (a : AtomPrefix y x) (e : x = .nil) : y = .nil := by
  induction a with
  | columns pre =>
    subst_vars
    exact Raw.Scope.cols_inj (List.eq_nil_of_prefix_nil pre)
  | heads => contradiction
  | inside => contradiction
  | trans _ _ ih jh => exact ih (jh e)

private theorem flat_snoc : Flat u (h.snoc c) ↔
    Flat u h ∧ Naked c ∧ ∀ e ∈ c.entries, e.1 ≤ u+1 := by
  simp only [Flat,Expr.columns,List.mem_append,List.mem_singleton,or_imp,forall_and,
    forall_eq]
  tauto

/-- Truncation at any atom within a flat attached height. -/
theorem AtomPrefix.flat (a : AtomPrefix y x) (f : Flat b.columns.length x)
    (g : Generated (b.snoc (P.snoc p x))) :
    Flat b.columns.length y ∧ Path (b.snoc (P.snoc p y)) (b.snoc (P.snoc p x)) := by
  induction a with
  | columns pre => exact ⟨fun v hv => f v (pre.subset hv),height g pre⟩
  | heads nc pre =>
    obtain ⟨left,hs,bd⟩ := flat_snoc.mp f
    exact ⟨flat_snoc.mpr ⟨left,fun e he => hs e (pre.subset he),fun e he => bd e (pre.subset he)⟩,
      inner_heads g nc pre hs bd⟩
  | @inside x y b' c p' a _ =>
    have empty : x = .nil := (flat_snoc.mp f).2.1 (p',x) (by simp [Column.entries])
    rw [a.from_nil empty,← empty]
    exact ⟨f,.refl⟩
  | trans _ _ ih jh =>
    obtain ⟨fy,step⟩ := jh f g
    obtain ⟨fz,rest⟩ := ih fy (generated g step)
    exact ⟨fz,rest.trans step⟩

/-- Every head carries a flat height at its own outside address. This is stable
under truncation, including the stage when the last head has become bare. -/
def FlatRows (x : Expr) : Prop := ∀ i d, x.columns[i]? = some d →
  ∀ e ∈ d.entries, Flat i e.2

private theorem FlatRows.prefix (f : FlatRows x) (pre : y.columns <+: x.columns) : FlatRows y := by
  intro i d e
  apply f
  obtain ⟨cs,h⟩ := pre
  rw [← h,List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).choose,e]

private theorem rows_snoc : FlatRows (b.snoc c) ↔
    FlatRows b ∧ ∀ e ∈ c.entries, Flat b.columns.length e.2 := by
  constructor
  · intro f
    exact ⟨f.prefix ⟨[c],rfl⟩,f _ _ List.getElem?_concat_length⟩
  rintro ⟨f,z⟩ i d h
  rw [Expr.columns] at h
  by_cases hi : i < b.columns.length
  · rw [List.getElem?_append_left hi] at h
    exact f i d h
  have lt := (List.getElem?_eq_some_iff.mp h).choose
  simp only [List.length_append,List.length_singleton] at lt
  rw [show i = b.columns.length by omega,List.getElem?_concat_length] at h
  obtain rfl := Option.some.inj h
  rwa [show i = b.columns.length by omega]

theorem AtomPrefix.rows (a : AtomPrefix y x) (f : FlatRows x) (g : Generated x) :
    FlatRows y ∧ Path y x := by
  induction a with
  | columns pre => exact ⟨f.prefix pre,R4Prefix.columns g pre⟩
  | heads nc pre =>
    obtain ⟨left,last⟩ := rows_snoc.mp f
    exact ⟨rows_snoc.mpr ⟨left,fun e he => last e (pre.subset he)⟩,R4Prefix.heads g nc pre⟩
  | @inside x y b c p a _ =>
    obtain ⟨left,last⟩ := rows_snoc.mp f
    obtain ⟨fy,path⟩ := a.flat (last (p,x) (by simp [Column.entries])) g
    refine ⟨rows_snoc.mpr ⟨left,?_⟩,path⟩
    intro e he
    rcases List.mem_append.mp he with h|h
    · exact last e (List.mem_append_left _ h)
    obtain rfl := List.mem_singleton.mp h
    exact fy
  | trans _ _ ih jh =>
    obtain ⟨fy,step⟩ := jh f g
    obtain ⟨fz,rest⟩ := ih fy (generated g step)
    exact ⟨fz,rest.trans step⟩

theorem letter_flat {a : Letter} (ok : Valid u a) : Flat u (WeakE.Cover.height u a) := by
  rw [LetterBridge.height_eq]
  intro d hd
  rw [LetterHeight.height_cols] at hd
  cases a using WithBot.recBotCoe with
  | bot =>
    obtain rfl : d = bare (u+1) := List.mem_singleton.mp hd
    simp [Naked,bare,Column.entries]
  | coe t =>
    let z := (ofLex t).2
    have le : z.untopD u ≤ u := by
      change z = ⊤ ∨ z < (u : WithTop Nat) at ok
      cases e : z using WithTop.recTopCoe with
      | top => simp
      | coe v =>
        rw [e] at ok
        exact (WithTop.coe_lt_coe.mp (ok.resolve_left WithTop.coe_ne_top)).le
    change d ∈ List.replicate (ofLex t).1 (two (u+1) (u+1)) ++
      [two (u+1) (z.untopD u+1)] at hd
    rcases List.mem_append.mp hd with hd|hd
    · obtain rfl := (List.mem_replicate.mp hd).2
      simp [Naked,two,bare,Column.entries]
    obtain rfl := List.mem_singleton.mp hd
    simp [Naked,two,bare,Column.entries,le]

theorem reads_flat {w : List Letter} (r : Reads u c w) :
    ∀ e ∈ c.entries, Flat u e.2 := by
  induction r with
  | nil => simp [Column.entries]
  | add _ _ _ ok ih =>
    intro e he
    rcases List.mem_append.mp he with h|h
    · exact ih _ h
    obtain rfl := List.mem_singleton.mp h
    exact letter_flat ok

theorem shape_flat (shape : Shape X) : FlatRows X.val := by
  intro i d e
  obtain ⟨_,r⟩ := (shape i d e).1
  exact reads_flat r

/-- No global totality or well-order assumption for any shaped input. -/
theorem shaped (shape : Shape X) (a : AtomPrefix y X.val) : Path y X.val :=
  (a.rows (shape_flat shape) X.property.1).2

open LetterHeight (physical Row entries_physical)

/-- `i` is zero-based. The kept head has printed pointer `s[i].1+1`. -/
theorem at_index {s : Row} (g : Generated (b.snoc (physical u s))) (hi : i < s.length) :
    Path (b.snoc ((physical u (s.take i)).snoc (s[i].1+1) (WeakE.Cover.height u s[i].2)))
      (b.snoc (physical u s)) := by
  apply heads g (by simp)
  rw [← LetterBridge.physical_snoc,entries_physical,entries_physical,Prod.mk.eta,
    ← List.take_succ_eq_append_getElem hi]
  exact (List.take_prefix _ _).map _

/-- Strip all columns after the first seam of an actual expansion. No hypotheses
on the copied body are needed. The initial expansion makes the path nonempty. -/
theorem first_seam {n : Nat} {body : List Column} (g : Generated (b.snoc d))
    (step : Raw.fs (b.snoc d) n = some (Expr.ofColumns (b.columns ++ c :: body))) :
    Relation.TransGen Raw.Step (b.snoc c) (b.snoc d) := by
  have s : Raw.Step (Expr.ofColumns (b.columns ++ c :: body)) (b.snoc d) := ⟨by simp,n,step⟩
  refine .tail' (columns (generated g (.single s)) ?_) s
  rw [TBMSY.Band.list_columns,Expr.columns]
  exact ⟨body,by simp⟩

#print axioms AtomPrefix.flat
#print axioms AtomPrefix.rows
#print axioms letter_flat
#print axioms reads_flat
#print axioms shape_flat
#print axioms shaped
#print axioms at_index
#print axioms first_seam
end R4Prefix
