import R4SearchAdvance

/-! From the bare control at y to the literal joined row at x, by taking [1]
    and deleting the shifted interior columns at index zero. -/
set_option autoImplicit false
namespace WeakE.Cover.Search
open WordPrice LetterBridge TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open KCheck.UnderK.Second
open LetterHeight (Row letters physical survivors Good Legal)

variable {X : Segment} {i j u p x c y D : Nat} {s t P Q : Row} {w β v : List Letter}
  {a : Letter} {b : Expr}

/-- An ordinary prefix of `X`, with its original columns and indices. -/
structure Base (X : Segment) (x : Nat) (b : Expr) : Prop where
  size : b.columns.length = x
  keep : ∀ i, i < x → b.columns[i]? = X.val.columns[i]?

def bareEnd (b : Expr) (x y : Nat) (Q : Row) : Expr :=
  b.snoc ((physical x Q).snoc (y+1) .nil)

theorem decomp_at (e : b.columns[y]? = some (physical y s)) :
    b.columns = b.columns.take y ++ physical y s :: b.columns.drop (y+1) := by
  obtain ⟨hy,h⟩ := List.getElem?_eq_some_iff.mp e
  exact (List.take_append_drop y b.columns).symm.trans (by rw [List.drop_eq_getElem_cons hy,h])

theorem shift_zero (y : Nat) (Q : Row) : Q.map (LetterHeight.shift y 0) = Q := by
  conv_rhs => rw [← List.map_id Q]
  apply List.map_congr_left
  rintro ⟨p,a⟩ _
  have h : LetterHeight.move y 0 a = a := by
    cases a using WithBot.recBotCoe with
    | bot => rfl
    | coe t =>
      have hf : bump y 0 = id := by funext z; simp [bump]
      simp [LetterHeight.move,hf]
  simp [LetterHeight.shift,h,bump]

def rest (b : Expr) (x y : Nat) :=
  (b.columns.drop (y+1)).map (raiseColumn (y+1) (x-y))

theorem one_copy (base : Base X x b) (yx : y < x) (e : X.val.columns[y]? = some (physical y s))
    (rs : Readable y s) (rq : Readable x Q) :
    Raw.fs (bareEnd b x y Q) 1 = some (Expr.ofColumns (b.columns ++
      physical x (Q ++ survivors s Q) :: rest b x y)) := by
  have d := decomp_at ((base.keep y yx).trans e)
  have len : (b.columns.take y).length = y := List.length_take_of_le (by rw [base.size];omega)
  have gap : (b.columns.drop (y+1)).length + 1 = x-y := by rw [List.length_drop,base.size]; omega
  have eq := Nat.add_sub_of_le yx.le
  have h := LetterHeight.fs_blocks _ _ d len gap rs.good
    (show Good (y+(x-y)) Q by rw [eq]; exact rq.good) 1
  simpa only [bareEnd, List.range'_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    LetterHeight.block, Nat.zero_add, Nat.zero_mul, Nat.one_mul, shift_zero, eq, rest] using h

/-- All shifted interior columns have `Reads` at their actual new positions. -/
theorem rest_reads (shape : Shape X) (base : Base X x b) (yx : y < x)
    (j : Nat) (d : Column) (e : (rest b x y)[j]? = some d) :
    ∃ w, Reads (x+1+j) d w := by
  rw [rest,List.getElem?_map,List.getElem?_drop,Option.map_eq_some_iff] at e
  obtain ⟨a,ha,rfl⟩ := e
  have lt := (List.getElem?_eq_some_iff.mp ha).choose
  rw [base.size] at lt
  obtain ⟨w,hw⟩ := (shape (y+1+j) a ((base.keep _ lt).symm.trans ha)).1
  have r := reads_raise y (x-y) (by omega) hw
  rw [bump,if_neg (by omega),show y+1+j+(x-y) = x+1+j by omega] at r
  exact ⟨_,r⟩

/- The three erasure lemmas are local copies of the private `CoverRows` proof.
   `Cover.delete` returns a comparison but discards the actual Raw path. -/
private theorem erase_stack (u n : Nat) :
    Trim.Cut (u+1) n (Expr.ofColumns (List.replicate n (two (u+1) (u+1)))) .nil := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    unfold Expr.ofColumns
    rw [List.replicate_succ', List.foldl_append]
    exact .step (.ordinary _ _ _ (by omega) (by omega) (.inl (by simp [bare]))) ih

private theorem erase_height {a : Letter} {b : Expr} {c : Column}
    (parent : p < b.columns.length) (ok : Valid b.columns.length a)
    (prev : Relation.ReflTransGen Raw.Step b (b.snoc c)) :
    Relation.ReflTransGen Raw.Step b (b.snoc (c.snoc (p+1) (height b.columns.length a))) := by
  have bareEnd (s : Column) : Trim.Erase 0 (Trim.put b s (p+1) .nil) b :=
    .ordinary _ _ _ (by omega) (by omega) (.inr (by omega))
  cases a using WithBot.recBotCoe with
  | bot =>
    by_cases nc : c = .nil
    · subst c
      have strip := Trim.Erase.special (k := 0) b (p+1) .nil
      rw [Nat.zero_add] at strip
      exact walk_path ((Trim.Cut.one strip).add (.one (bareEnd _))).walk
    · apply prev.tail
      refine ⟨by simp, 0, ?_⟩
      change run 0 (b.snoc (c.snoc (p+1) (.snoc .nil (bare (b.columns.length+1))))) 0 = _
      simp [run, locate, bare, nc, TBMS.Floor.refine]
  | coe t =>
    let u := b.columns.length
    let z := (ofLex t).2
    have hz : z.untopD u ≤ u := by
      cases h : z using WithTop.recTopCoe with
      | top => simp
      | coe v =>
        change z = ⊤ ∨ z < (u : WithTop Nat) at ok
        rw [h] at ok
        rw [WithTop.untopD_coe]
        exact (WithTop.coe_lt_coe.mp (ok.resolve_left WithTop.coe_ne_top)).le
    unfold z at hz
    have s : Trim.Cut (u+1) ((ofLex t).1 + 1) (height u ↑t) .nil := by
      rw [height_pos]
      exact .step (.ordinary _ _ _ (by omega) (by omega) (.inl (by simp [bare]))) (erase_stack _ _)
    have s' : Trim.Cut (0 + b.columns.length + 1) ((ofLex t).1 + 1) (height u ↑t) .nil := by
      rw [Nat.zero_add]; exact s
    exact walk_path (((s'.inside b c (p+1)).add (.one (bareEnd _))).walk)

private theorem erase_column {b : Expr} {c : Column} {w : List Letter}
    (h : Reads b.columns.length c w) : Relation.ReflTransGen Raw.Step b (b.snoc c) := by
  induction h with
  | nil => exact .single ⟨by simp, 0, by rw [Raw.fs, run]⟩
  | add _ hp _ ok ih => exact erase_height hp ok ih

theorem erase_body (b : Expr) (body : List Column)
    (read : ∀ j d, body[j]? = some d → ∃ w, Reads (b.columns.length + j) d w) :
    Relation.ReflTransGen Raw.Step b (body.foldl Expr.snoc b) := by
  induction body using List.reverseRecOn with
  | nil => exact .refl
  | append_singleton body d ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    have len : (body.foldl Expr.snoc b).columns.length = b.columns.length + body.length := by
      have he : body.foldl Expr.snoc b = Expr.ofColumns (b.columns ++ body) := by
        rw [Expr.ofColumns,List.foldl_append,show b.columns.foldl Expr.snoc .nil = b from Trim.recover b]
      rw [he,TBMSY.Band.list_columns,List.length_append]
    obtain ⟨w,r⟩ := read _ _ List.getElem?_concat_length
    rw [← len] at r
    apply Relation.ReflTransGen.trans _ (erase_column r)
    apply ih
    intro j d h
    exact read j d ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose).trans h)

theorem native_advance (shape : Shape X) (base : Base X x b) (yx : y < x)
    (e : X.val.columns[y]? = some (physical y s)) (rs : Readable y s) (rq : Readable x Q) :
    Relation.TransGen Raw.Step (b.snoc (physical x (Q ++ survivors s Q))) (bareEnd b x y Q) := by
  have step := one_copy base yx e rs rq
  rw [Expr.ofColumns,List.foldl_append,show b.columns.foldl Expr.snoc .nil = b from Trim.recover b,
    List.foldl_cons] at step
  refine .tail' (erase_body _ _ ?_) ⟨by simp [bareEnd],1,step⟩
  simpa only [Expr.columns,List.length_append,List.length_singleton,base.size] using
    rest_reads shape base yx

#print axioms one_copy
#print axioms native_advance
end WeakE.Cover.Search
