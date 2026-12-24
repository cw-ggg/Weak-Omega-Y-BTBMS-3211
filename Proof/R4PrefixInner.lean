import R4PrefixHeads

/-! Unconditional clipping in a last height. The donor at the host itself is safe
against a bare shell, since its final entry contains the active nonempty height. -/
set_option autoImplicit false
namespace R4Prefix
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second
open TBMS.Geometry
variable {b h x y : Expr} {P c d : Column} {p r : Nat} {es : List Entry}

/-- Every query token is bare. -/
def Naked (c : Column) : Prop := ∀ e ∈ c.entries, e.2 = .nil

private theorem retain_live {s t : List Entry} (q : ∀ e ∈ t, e.2 = .nil)
    (high : x ≠ .nil) (p k n : Nat) : retain k n (s ++ [(p,x)]) t ≠ [] := by
  have cmp : TBMS.Native.cmp (raise k n x) .nil = .gt := by
    cases x with
    | nil => contradiction
    | snoc b c =>
      rw [TBMS.Native.cmp,expr_comparators,raised_columns,Expr.columns,Expr.columns]
      cases b.columns <;> rfl
  induction s generalizing t with
  | nil =>
    rw [List.nil_append]
    induction t with
    | nil => rw [retain]; simp
    | cons a t ih =>
      rw [retain,q a List.mem_cons_self,cmp]
      exact ih (fun b h => q b (List.mem_cons_of_mem _ h))
  | cons a s ih =>
    rw [List.cons_append]
    induction t with
    | nil => rw [retain]; simp
    | cons b t jh =>
      rw [retain]
      have qt : ∀ e ∈ t, e.2 = .nil := fun e h => q e (List.mem_cons_of_mem _ h)
      cases TBMS.Native.cmp (raise k n a.2) b.2 with
      | lt => exact ih q
      | eq => exact ih qt
      | gt => exact jh qt

/-- The enclosing head is part of the donor. Its nonempty height survives a bare query. -/
theorem self_one (b h : Expr) (P : Column) (p : Nat) (nc : c ≠ .nil) (hs : Naked c) :
    ∃ y, Raw.fs (b.snoc (P.snoc p (h.snoc (c.snoc (b.columns.length+1) .nil)))) 1 = some y := by
  let i := b.columns.length + 1
  let x := h.snoc (c.snoc i .nil)
  let z := b.snoc (P.snoc p x)
  have l : locate i x = some ⟨i,i+h.columns.length+1,c,0,false⟩ := by
    simp [x,locate,nc]
  have hi : z.columns.length = i := by simp [z,Expr.columns,i]
  have idx : z.columns[i-0-1]? = some (P.snoc p x) := List.getElem?_concat_length
  have ret : retain i (i+h.columns.length+1-i) (P.snoc p x).entries c.entries ≠ [] :=
    retain_live (s:=P.entries) hs (by simp [x]) _ _ _
  change ∃ y, Raw.fs (b.snoc (P.snoc p x)) 1 = some y
  rw [Raw.fs,run,Nat.zero_add,l]
  simp only [Bool.false_eq_true,false_and,false_or,if_false,show b.columns.length+1=i from rfl,lt_self_iff_false]
  change ∃ y, splice 0 z ⟨i,i+h.columns.length+1,c,1,false⟩ 1 = some y
  unfold splice
  rw [if_neg (by simp [hi,i]; omega)]
  dsimp only
  rw [idx,Option.getD_some,if_neg (fun e => ret e.2.2)]
  exact ⟨_,rfl⟩

/-- Inner continuation control with a bare, nonempty shell. This includes `r = host`. -/
theorem inner_erase (g : Generated (b.snoc (P.snoc p (h.snoc (c.snoc r .nil)))))
    (nc : c ≠ .nil) (hs : Naked c) (le : r ≤ b.columns.length+1) :
    Path (b.snoc (P.snoc p (h.snoc c))) (b.snoc (P.snoc p (h.snoc (c.snoc r .nil)))) := by
  apply (Ctx.root.push b P p).erase nc g
  · rcases le.eq_or_lt with rfl|lt
    · exact .inr (self_one b h P p nc hs)
    exact .inl ⟨by simpa using lt,trivial⟩
  · intro j hj _ _ _
    exact .inl ⟨by simpa using hj.trans_le le,trivial⟩

/-- Remove arbitrary heads pointing before the outer host. Heights of the retained
and removed heads are unrestricted. -/
theorem inner_below (g : Generated (b.snoc (P.snoc p (h.snoc d)))) (nc : c ≠ .nil)
    (eq : d.entries = c.entries ++ es) (bd : Ctx.Below (b.columns.length+1) es) :
    Path (b.snoc (P.snoc p (h.snoc c))) (b.snoc (P.snoc p (h.snoc d))) := by
  apply (Ctx.root.push b P p).heads_below h (b.columns.length+1) _ nc g eq bd
  exact fun _ hj _ _ _ => .inl ⟨by simpa using hj,trivial⟩

/-- For a column of bare heads, allow pointers to the enclosing host as well. -/
theorem inner_heads (g : Generated (b.snoc (P.snoc p (h.snoc d)))) (nc : c ≠ .nil)
    (pre : c.entries <+: d.entries) (hs : Naked d)
    (bd : ∀ e ∈ d.entries, e.1 ≤ b.columns.length+1) :
    Path (b.snoc (P.snoc p (h.snoc c))) (b.snoc (P.snoc p (h.snoc d))) := by
  obtain ⟨es,eq⟩ := pre
  induction es using List.reverseRecOn generalizing d with
  | nil => rw [List.append_nil] at eq; rw [column_eq eq]
  | append_singleton es e ih =>
    let a := Column.ofEntries (c.entries ++ es)
    have ea : a.entries = c.entries ++ es := entries_of_list _
    have last : e ∈ d.entries := by rw [← eq]; simp
    have sub : a.entries ⊆ d.entries := by
      rw [ea,← eq,← List.append_assoc]
      exact List.subset_append_left _ _
    have na : a ≠ .nil := by
      intro empty
      rw [empty,Column.entries] at ea
      exact nc (column_eq (List.append_eq_nil_iff.mp ea.symm).1)
    have ed : d = a.snoc e.1 .nil := column_eq (by
      rw [Column.entries,ea,← hs e last,Prod.mk.eta,List.append_assoc,eq])
    have ha : Naked a := fun v hv => hs v (sub hv)
    have step := inner_erase (p:=p) (h:=h) (r:=e.1) (ed ▸ g) na ha (bd e last)
    rw [← ed] at step
    exact (ih (generated g step) ha (fun v hv => bd v (sub hv)) ea.symm).trans step

/-- A sufficient shape for taking any prefix down to a head in a height. -/
def Flat (u : Nat) (x : Expr) : Prop :=
  ∀ d ∈ x.columns, Naked d ∧ ∀ e ∈ d.entries, e.1 ≤ u+1

theorem inner_prefix {ds : List Column} (g : Generated (b.snoc (P.snoc p x)))
    (flat : Flat b.columns.length x) (eq : x.columns = h.columns ++ d :: ds)
    (nc : c ≠ .nil) (pre : c.entries <+: d.entries) :
    Path (b.snoc (P.snoc p (h.snoc c))) (b.snoc (P.snoc p x)) := by
  obtain ⟨hs,bd⟩ := flat d (by rw [eq]; simp)
  have path := height (y := h.snoc d) g ⟨ds,by rw [eq,Expr.columns]; simp⟩
  exact (inner_heads (generated g path) nc pre hs bd).trans path

#print axioms self_one
#print axioms inner_erase
#print axioms inner_below
#print axioms inner_heads
#print axioms inner_prefix
end R4Prefix
