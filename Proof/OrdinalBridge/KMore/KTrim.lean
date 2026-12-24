import OrdinalBridge.KMore.KSecondExamples

/-! Local zero-index trimming on the right branch of an ordinary expression. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
namespace KCheck.UnderK.Second.Trim
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw

variable {k p m n : Nat} {x y z : Expr}

def put (b : Expr) (c : Column) (p : Nat) (x : Expr) := b.snoc (c.snoc p x)

/-- `k` is the enclosing owner. A special return erases a single column of
    the height of the only slot. An ordinary 0 removes its whole column. -/
inductive Erase : Nat → Expr → Expr → Prop
  | ordinary {k : Nat} (b : Expr) (c : Column) (p : Nat) (pos : 0 < p)
      (lt : p ≤ k + b.columns.length) (live : c ≠ .nil ∨ p ≠ k) :
      Erase k (put b c p .nil) b
  | special {k : Nat} (b : Expr) (p : Nat) (h : Expr) :
      Erase k (put b .nil p (h.snoc (bare (k+b.columns.length+1)))) (put b .nil p h)
  | inside {k : Nat} {x y : Expr} (b : Expr) (c : Column) (p : Nat) (e : Erase (k+b.columns.length+1) x y) :
      Erase k (put b c p x) (put b c p y)

private theorem splice0 {f : Focus} (lo : k < f.root) (hi : f.root ≤ k+x.columns.length)
    (v : f.root < f.tail) : splice k x f 0 = some (replace 0 0 [] f.level x) := by
  unfold splice
  rw [if_neg (by omega)]
  simp only [Nat.lt_irrefl, false_and, if_false, loop]

theorem recover (b : Expr) : Expr.ofColumns b.columns = b := by
  apply (cmp_eq_iff _ _).mp
  rw [TBMS.Native.cmp, expr_comparators, TBMSY.Band.list_columns]
  simpa only [TBMS.Native.cmp, expr_comparators] using (cmp_eq_iff b b).mpr rfl

/-- While moving through the enclosing slots, a root outside the current
    layer is handled by `replace` at the first enclosing layer containing it. -/
private theorem Erase.sound (e : Erase k x y) : ∃ f,
    locate k x = some f ∧ (f.special = true → f.level ≠ 0) ∧
    (f.special = false → 0 < f.root ∧ f.root < f.tail ∧ replace 0 0 [] f.level x = y) ∧
    (f.special = true ∨ k < f.root → run k x 0 = some y) := by
  induction e with
  | @ordinary k b c p pos lt live =>
    refine ⟨⟨p,k+b.columns.length+1,c,0,false⟩, ?_, by simp, ?_, ?_⟩
    · simp only [put, locate, Option.some.injEq, Focus.mk.injEq, true_and, decide_eq_false_iff_not]
      tauto
    · intro _
      refine ⟨pos, Nat.lt_succ_of_le lt, ?_⟩
      rw [put, replace, fixed0, List.append_nil]
      exact recover b
    · simp only [Bool.false_eq_true, false_or]
      intro lo
      rw [put, run, locate]
      apply Eq.trans (splice0 (f := ⟨p,k+b.columns.length+1,c,0,false⟩) lo
        (by simp [Expr.columns]; omega) (Nat.lt_succ_of_le lt))
      rw [replace, fixed0, List.append_nil]
      exact congrArg some (recover b)
  | @special k b p h =>
    let i := k+b.columns.length+1
    have m : locate i (h.snoc (bare i)) = some ⟨i,i+h.columns.length+1,.nil,0,true⟩ := by
      simp [bare, locate, show 0 < i by unfold i; omega]
    refine ⟨⟨i,i+h.columns.length+1,.nil,1,true⟩, ?_, by simp, by simp, ?_⟩
    · unfold put
      rw [locate, m]; rfl
    · intro _
      unfold put
      rw [run, m]; rfl
  | @inside k x y b c p e ih =>
    obtain ⟨f,l,s,r,t⟩ := ih
    refine ⟨above f, ?_, by simp [above], ?_, ?_⟩
    · rw [put, locate, l]
    · intro h
      obtain ⟨a,d,u⟩ := r h
      exact ⟨a,d,by simp [put, above, replace, fixed0, fixedCol, u, bump]⟩
    · intro ok
      unfold put
      rw [run, l]
      simp only [if_neg (show ¬(f.special = true ∧ f.level = 0) from fun h => s h.1 h.2)]
      split
      next h => rw [t h]; rfl
      next h =>
        have ns : f.special = false := by cases he : f.special <;> simp_all
        have lo : k < f.root := ok.resolve_left (by simp [above, ns])
        have hi : f.root ≤ k+b.columns.length+1 := by omega
        obtain ⟨_,d,u⟩ := r ns
        rw [splice0 (f := above f) lo (by simpa [Expr.columns, above, Nat.add_assoc] using hi) d]
        simp [above, replace, fixed0, fixedCol, bump, u]

theorem Erase.fs (e : Erase 0 x y) : Raw.fs x 0 = some y := by
  obtain ⟨f,_,_,r,t⟩ := e.sound
  apply t
  cases h : f.special with
  | true => exact .inl rfl
  | false => exact .inr (r h).1

inductive Cut : Nat → Nat → Expr → Expr → Prop
  | nil {k : Nat} (x : Expr) : Cut k 0 x x
  | step {k n : Nat} {x y z : Expr} (a : Erase k x y) (b : Cut k n y z) : Cut k (n+1) x z

theorem Cut.add (a : Cut k m x y) (b : Cut k n y z) : Cut k (m+n) x z := by
  induction a with
  | nil => simpa using b
  | step e _ ih => rw [Nat.succ_add]; exact .step e (ih b)

theorem Cut.inside (b : Expr) (c : Column) (p : Nat) (h : Cut (k+b.columns.length+1) n x y) :
    Cut k n (put b c p x) (put b c p y) := by
  induction h with
  | nil => exact .nil _
  | step e _ ih => exact .step (.inside b c p e) ih

theorem Cut.walk (h : Cut 0 n x y) : Raw.walk x (List.replicate n 0) = some y := by
  induction h with
  | nil => rfl
  | @step n x y z e _ ih =>
    have ne : x ≠ .nil := by cases e <;> simp [put]
    rw [List.replicate_succ, Raw.walk, if_neg ne, e.fs, Option.bind_some]
    exact ih

theorem Cut.cast (a : Cut k m x y) (eq : m = n) : Cut k n x y := eq ▸ a

theorem Cut.one (a : Erase k x y) : Cut k 1 x y := .step a (.nil _)

theorem stripSingle (b : Expr) (eq : k+b.columns.length = p) (h : k < p) :
    Cut k 2 (b.snoc (single p)) b := by
  subst p
  exact .step (.special b _ .nil) (.one (.ordinary b .nil _ (by omega) le_rfl (.inr (by omega))))

theorem zLength (p n : Nat) : (Z p n).columns.length = 3+n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Z_succ, Expr.columns, ih, Nat.add_assoc]

theorem stripTail (p n : Nat) : Cut (p+1) (2*n) (Z p n) (V p) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [Z_succ]
    exact ((stripSingle (Z p n) (k:=p+1) (p:=p+4+n) (by rw [zLength]; omega)
      (by omega)).add ih).cast (by omega)

/-- A fixed-length zero segment, derived one physical column at a time. -/
scoped macro "trim_steps" : tactic => `(tactic|
  (repeat' first
    | exact Cut.nil _
    | apply Cut.step
    | apply Erase.special
    | apply Erase.ordinary <;> (simp [Expr.columns, put, one, block, wrap, bare, row, two] <;> omega)
    | apply Erase.inside))

def baseU (p : Nat) := Expr.ofColumns [two (p+1) (p+1),
  row (p+2) (.snoc .nil (two (p+3) (p+1)))]

theorem stripZ (p n : Nat) : Cut (p+1) (2*n+5) (Z p n) .nil := by
  apply (stripTail p n).add
  change Cut (p+1) 5 ((baseU p).snoc (single (p+3))) .nil
  have s : Cut (p+1) 2 ((baseU p).snoc (single (p+3))) (baseU p) :=
    stripSingle _ rfl (by omega)
  refine s.add (n:=3) ?_
  change Cut (p+1) 3 ((Expr.snoc .nil (two (p+1) (p+1))).snoc
    (row (p+2) (.snoc .nil (two (p+3) (p+1))))) .nil
  trim_steps

theorem start {a : Nat} {t : List Nat} (ne : x ≠ .nil) (h : Raw.fs x a = some y)
    (w : Raw.walk y t = some z) : Raw.walk x (a :: t) = some z := by
  rw [Raw.walk, if_neg ne, h, Option.bind_some, w]

#print axioms Erase.fs
#print axioms Cut.walk
#print axioms stripZ
end KCheck.UnderK.Second.Trim
