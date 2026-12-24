import BGRight
import OrdinalBridge.KMore.KTrim

/-! Actual removal of whole columns at any depth of the final branch. -/
set_option autoImplicit false
namespace R4Prefix
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second
open TBMSY.BTBMS.NER.Raw.Scope

/-- The result is on the left, as in `Raw.Step`. -/
abbrev Path := Relation.ReflTransGen Raw.Step

variable {k n p : Nat} {x y b : Expr} {c : Column}

theorem generated (g : Generated x) (w : Path y x) : Generated y := by
  obtain ⟨i,s⟩ := g
  exact ⟨i,w.trans s⟩

/-- `k` is the printed address of the current host, or 0 at the outer layer. -/
inductive Ctx : Nat → Type where
  | root : Ctx 0
  | push {k : Nat} (C : Ctx k) (b : Expr) (c : Column) (p : Nat) : Ctx (k+b.columns.length+1)

namespace Ctx

noncomputable def fill : {k : Nat} → Ctx k → Expr → Expr
  | _, .root, x => x
  | _, .push C b c p, x => C.fill (b.snoc (c.snoc p x))

@[simp] theorem root_fill (x : Expr) : root.fill x = x := rfl
@[simp] theorem push_fill (C : Ctx k) (b : Expr) (c : Column) (p : Nat) (x : Expr) :
    (C.push b c p).fill x = C.fill (b.snoc (c.snoc p x)) := rfl

theorem ok (C : Ctx k) (g : Generated (C.fill x)) : ∃ A, OK A k k x := by
  induction C generalizing x with
  | root => exact ⟨_,generated_ok g⟩
  | push C b c p ih =>
    rw [push_fill] at g
    obtain ⟨_,s⟩ := ih g
    exact ⟨_,(last_fits (ok_snoc.mp s).2).2.2.2.2⟩

theorem trim (C : Ctx k) (e : Trim.Cut k n x y) : Path (C.fill y) (C.fill x) := by
  induction C generalizing x y with
  | root => exact walk_path e.walk
  | push C b c p ih => exact ih (e.inside b c p)

private theorem lift_special (C : Ctx k) {f : Focus} (l : locate k x = some f)
    (s : f.special = true) (d : f.level ≠ 0) (r : run k x n = some y) :
    Raw.fs (C.fill x) n = some (C.fill y) := by
  induction C generalizing x y f with
  | root => exact r
  | push C b c p ih =>
    rw [push_fill,push_fill]
    apply ih (f := above f)
    · rw [locate,l]
    · exact s
    · exact Nat.succ_ne_zero _
    · simp [run,l,s,d,r]

theorem fill_ne (C : Ctx k) (ne : x ≠ .nil) : C.fill x ≠ .nil := by
  induction C generalizing x with
  | root => exact ne
  | push _ _ _ _ ih => rw [push_fill]; exact ih (by simp)

/-- Keep exactly one copy of the enclosing head, even if it is not the first. -/
private theorem marker (C : Ctx k) (pos : 0 < k) (h : Expr) :
    Path (C.fill h) (C.fill (h.snoc (bare k))) := by
  cases C with
  | root => contradiction
  | @push k C b c p =>
    let i := k+b.columns.length+1
    have l : locate i (h.snoc (bare i)) = some ⟨i,i+h.columns.length+1,.nil,0,true⟩ := by
      simp [locate,bare,i]
    rw [push_fill,push_fill]
    refine .single ⟨C.fill_ne (by simp),if c = .nil then 0 else 1,?_⟩
    apply C.lift_special (f := ⟨i,i+h.columns.length+1,.nil,1,true⟩)
    · rw [locate,l]; rfl
    · rfl
    · exact Nat.succ_ne_zero _
    · rw [run,l]
      by_cases a : c = .nil <;> simp [a,dropLast,TBMS.Floor.refine]

private theorem bare_end (C : Ctx k) (g : Generated (C.fill (b.snoc (c.snoc p .nil)))) :
    Path (C.fill b) (C.fill (b.snoc (c.snoc p .nil))) := by
  obtain ⟨_,s⟩ := C.ok g
  obtain ⟨pos,lt,_⟩ := last_fits (ok_snoc.mp s).2
  change 0 < p at pos
  change p < k+b.columns.length+1 at lt
  by_cases a : c ≠ .nil ∨ p ≠ k
  · exact C.trim (.one (.ordinary _ _ _ pos (by omega) a))
  obtain ⟨rfl,rfl⟩ := not_or.mp a |>.imp not_not.mp not_not.mp
  exact C.marker pos b

/-- Drop an arbitrary suffix, keeping the enclosing head in every frame. -/
theorem append {k : Nat} (C : Ctx k) (b x : Expr) (g : Generated (C.fill (b.append x))) :
    Path (C.fill b) (C.fill (b.append x)) := by
  cases x with
  | nil => rw [Expr.append_nil]
  | snoc x c =>
    rw [Expr.append_snoc] at g ⊢
    have step : Path (C.fill (b.append x)) (C.fill ((b.append x).snoc c)) := by
      cases c with
      | nil =>
        obtain ⟨_,s⟩ := C.ok g
        have z := ok_nil s
        cases C with
        | root => exact .single ⟨by simp,0,by rw [root_fill,Raw.fs,run]; rfl⟩
        | push => contradiction
      | snoc d p h =>
        have nilapp : Expr.nil.append h = h := cols_inj (by rw [Expr.columns_append]; rfl)
        have cut := (C.push (b.append x) d p).append .nil h (by rw [nilapp,push_fill]; exact g)
        simp only [nilapp,push_fill] at cut
        exact (C.bare_end (generated g cut)).trans cut
    exact (C.append b x (generated g step)).trans step
termination_by sizeOf x
decreasing_by all_goals subst_vars; simp only [Expr.snoc.sizeOf_spec,Column.snoc.sizeOf_spec]; omega

theorem columns (C : Ctx k) (g : Generated (C.fill x)) (pre : y.columns <+: x.columns) :
    Path (C.fill y) (C.fill x) := by
  obtain ⟨cs,e⟩ := pre
  have eq : y.append (Expr.ofColumns cs) = x := cols_inj (by
    rw [Expr.columns_append,TBMSY.Band.list_columns,e])
  rw [← eq] at g ⊢
  exact C.append _ _ g

end Ctx

theorem columns (g : Generated x) (pre : y.columns <+: x.columns) : Path y x :=
  Ctx.root.columns g pre

theorem height (g : Generated (b.snoc (c.snoc p x))) (pre : y.columns <+: x.columns) :
    Path (b.snoc (c.snoc p y)) (b.snoc (c.snoc p x)) :=
  (Ctx.root.push b c p).columns g pre

theorem to_bare (g : Generated (b.snoc (c.snoc p x))) :
    Path (b.snoc (c.snoc p .nil)) (b.snoc (c.snoc p x)) :=
  height g List.nil_prefix

#print axioms Ctx.append
#print axioms Ctx.columns
#print axioms columns
#print axioms height
#print axioms to_bare
end R4Prefix
