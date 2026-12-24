import R4PrefixSplice

/-! Remove later entries by induction on the printed parent of each bare control. -/
set_option autoImplicit false
namespace R4Prefix
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw TBMS.Geometry
variable {k p r n : Nat} {x y b : Expr} {c d : Column} {es : List Entry}

namespace Ctx

/-- If the donor lies before all enclosing heads the positive splice is automatic.
Otherwise it suffices that index one exists on this branch. -/
def Live (C : Ctx k) (b : Expr) (r : Nat) : Prop :=
  ∀ c : Column, c ≠ .nil → Generated (C.fill (b.snoc (c.snoc r .nil))) →
    C.Free r ∨ ∃ y, Raw.fs (C.fill (b.snoc (c.snoc r .nil))) 1 = some y

theorem heads_below (C : Ctx k) (b : Expr) (n : Nat) (live : ∀ j < n, C.Live b j)
    (nc : c ≠ .nil) (g : Generated (C.fill (b.snoc d))) (e : d.entries = c.entries ++ es)
    (bd : Below n es) : Path (C.fill (b.snoc c)) (C.fill (b.snoc d)) := by
  induction n using Nat.strong_induction_on generalizing c d es with
  | h n ih =>
    induction es using List.reverseRecOn generalizing d with
    | nil =>
      rw [List.append_nil] at e
      rw [column_eq e]
    | append_singleton es u prev =>
      obtain ⟨r,h⟩ := u
      let a := Column.ofEntries (c.entries ++ es)
      have eq : d = a.snoc r h := column_eq (by
        rw [e,Column.entries,show a.entries = _ from entries_of_list (c.entries ++ es),List.append_assoc])
      subst d
      have na : a ≠ .nil := by
        intro empty
        have t : c.entries ++ es = [] := (entries_of_list _).symm.trans (congrArg Column.entries empty)
        exact nc (column_eq (List.append_eq_nil_iff.mp t).1)
      have lt : r < n := bd (r,h) (by simp)
      have bare := (C.push b a r).columns (x := h) (y := .nil) g List.nil_prefix
      rw [push_fill,push_fill] at bare
      have gb := generated g bare
      obtain ⟨z,us,one,ez,small⟩ := C.seam gb na (live r lt a na gb)
      have down := ih r lt (fun j hj => live j (hj.trans lt)) na (generated gb one) ez small
      have drop := (down.trans one).trans bare
      exact (prev (generated g drop) (entries_of_list _) (fun v hv => bd v
        (List.mem_append_left _ hv))).trans drop

/-- A specified control only needs its own first step and smaller controls. -/
theorem erase (C : Ctx k) (nc : c ≠ .nil) (g : Generated (C.fill (b.snoc (c.snoc r .nil))))
    (first : C.Free r ∨ ∃ y, Raw.fs (C.fill (b.snoc (c.snoc r .nil))) 1 = some y)
    (lower : ∀ j < r, C.Live b j) : Path (C.fill (b.snoc c)) (C.fill (b.snoc (c.snoc r .nil))) := by
  obtain ⟨_,_,one,e,hi⟩ := C.seam g nc first
  exact (C.heads_below b r lower nc (generated g one) e hi).trans one

theorem heads (C : Ctx k) (nc : c ≠ .nil) (g : Generated (C.fill (b.snoc d)))
    (pre : c.entries <+: d.entries) (live : ∀ j, C.Live b j) :
    Path (C.fill (b.snoc c)) (C.fill (b.snoc d)) := by
  obtain ⟨es,e⟩ := pre
  obtain ⟨_,o⟩ := C.ok g
  apply C.heads_below b (k+b.columns.length+1) (fun j _ => live j) nc g e.symm
  intro v hv
  exact ((Raw.Scope.ok_snoc.mp o).2.2 v (e ▸ List.mem_append_right c.entries hv)).2.1

end Ctx

/-- Any nonempty prefix of the final outer column of any generated expression. -/
theorem heads (g : Generated (b.snoc d)) (nc : c ≠ .nil) (pre : c.entries <+: d.entries) :
    Path (b.snoc c) (b.snoc d) :=
  Ctx.root.heads nc g pre (fun _ _ _ _ => .inl trivial)

/-- Stop at the chosen outer head and retain a whole-column prefix of its height. -/
theorem head_height (g : Generated (b.snoc d)) (pre : (c.snoc p x).entries <+: d.entries)
    (ht : y.columns <+: x.columns) : Path (b.snoc (c.snoc p y)) (b.snoc d) := by
  have h := heads g (by simp) pre
  exact (height (generated g h) ht).trans h

theorem head_bare (g : Generated (b.snoc d)) (pre : (c.snoc p x).entries <+: d.entries) :
    Path (b.snoc (c.snoc p .nil)) (b.snoc d) := head_height g pre List.nil_prefix

/-- Right prefixes, closing all unfinished layers at the last retained atom.
A nonempty column and its initial head enter together. -/
inductive AtomPrefix : Expr → Expr → Prop where
  | columns {x y : Expr} (e : y.columns <+: x.columns) : AtomPrefix y x
  | heads {b : Expr} {c d : Column} (nc : c ≠ .nil) (e : c.entries <+: d.entries) :
      AtomPrefix (b.snoc c) (b.snoc d)
  | inside {x y b : Expr} {c : Column} {p : Nat} (e : AtomPrefix y x) :
      AtomPrefix (b.snoc (c.snoc p y)) (b.snoc (c.snoc p x))
  | trans {x y z : Expr} (a : AtomPrefix z y) (b : AtomPrefix y x) : AtomPrefix z x

/-- A sufficient structural condition for the general theorem. Only the case where the
root is itself an enclosing column can cause the positive splice to be unavailable. -/
def OneExists : Prop := ∀ x : Expr, Generated x → x ≠ .nil → ∃ y, Raw.fs x 1 = some y

private theorem AtomPrefix.fill (one : OneExists) (a : AtomPrefix y x) (C : Ctx k)
    (g : Generated (C.fill x)) : Path (C.fill y) (C.fill x) := by
  induction a generalizing k with
  | columns e => exact C.columns g e
  | heads nc e => exact C.heads nc g e (fun _ _ _ t => .inr (one _ t (C.fill_ne (by simp))))
  | @inside _ _ b c p _ ih => exact ih (C.push b c p) g
  | trans _ _ ih jh =>
    have h := jh C g
    exact (ih C (generated g h)).trans h

/-- Arbitrarily deep atom prefixes, conditional only on definedness at index one. -/
theorem AtomPrefix.path (a : AtomPrefix y x) (one : OneExists) (g : Generated x) : Path y x :=
  a.fill one Ctx.root g

/-- Equality of endpoints is the only reason to need a reflexive path. -/
theorem strict (h : Path y x) (ne : y ≠ x) : Relation.TransGen Raw.Step y x := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with e|p
  · exact (ne e.symm).elim
  exact p

#print axioms Ctx.erase
#print axioms Ctx.heads
#print axioms heads
#print axioms head_height
#print axioms head_bare
#print axioms AtomPrefix.path
#print axioms strict
end R4Prefix
