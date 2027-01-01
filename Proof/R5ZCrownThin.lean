import R5ZCrownThinOutput

/-! 薄词冠函数接口。外层整数表运算对任意单块实现有效。 -/
set_option autoImplicit false
namespace R5Z.CrownThin
open OmegaY.Normalization (normal)
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
open Thin (Shape Block)
open Letter (Relative)
open Cantor
open Cantor.Weak (Word)
variable {s t : Expr} {p : Word → Word}

/-- `primitive` 的输入域是单块。 -/
def BlockMap (p : Word → Word) : Prop := ∀ ⦃s : Expr⦄, Block s → Relative s → Primitive s.val (p s.val)

def applyCrown (p : Word → Word) (w : Word) := if w.length ≤ 1 then w else
  p (w.take (cut w)) ++ w.drop (cut w)

theorem apply_run (a : BlockMap p) (h : Shape t) (k : Relative t) :
    Run t.val (applyCrown p t.val) := by
  unfold Run applyCrown
  split
  · rfl
  next l =>
    have b := h.resolve_left (by intro e;rw [e] at l;exact l le_rfl)
    obtain ⟨s,u,g,z,w,_⟩ := Thin.split_two b
    rw [(cut_eq g z w).2.1]
    exact ⟨_,a g ((Thin.cons_relative g z w).mp k).1,rfl⟩

theorem apply_map (a : BlockMap p) : Weak.CrownMap (applyCrown p) :=
  fun {_} h k => (run_iff h k).mp (apply_run a h k)

theorem primitive_map : BlockMap primitive := by
  intro s h k
  have g := block_loop h k
  exact ⟨_,_,rfl,g,primitive_eq h g⟩

theorem primitive_loop (h : Block s) (k : Relative s) :
    Letter.Loop s t ↔ primitive s.val = t.val := by
  rw [block_iff h k,primitive_eq h (block_loop h k)]
  exact ⟨fun e => congrArg Subtype.val e.symm,fun e => Subtype.ext e.symm⟩

theorem primitive_ok : Weak.Primitive primitive := fun {_} h k =>
  (primitive_iff (Thin.Head.block (.inr h)) k).mp (primitive_map (Thin.Head.block (.inr h)) k)

def crown : Word → Word := applyCrown primitive

theorem crownMap : Weak.CrownMap crown := apply_map primitive_map

theorem crown_iff {y : Word} (h : Shape t) (k : Relative t) :
    Run t.val y ↔ y = crown t.val := by rw [run_iff h k,crownMap h k]

theorem expand_cnf {f : Word → Word} (hf : Weak.StrongMap f) (x : GeneratedExpr) :
    Weak.expand f crown (Weak.cnf primitive (Roots.raw x)) = Roots.raw x :=
  Weak.expand_cnf primitive_ok hf crownMap x

theorem cnf_expand {f : Word → Word} (hf : Weak.StrongMap f) (a : Weak.Pack)
    (h : Normal Y.score a.term) : (Weak.cnf primitive (Weak.expand f crown a)).term = a.term :=
  Weak.cnf_expand primitive_ok hf crownMap a h

end R5Z.CrownThin
