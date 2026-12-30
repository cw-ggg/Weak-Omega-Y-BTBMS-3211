import R5GlobalLevelRead

/-! 余类可由给定标准输入的原始词或森林判别。 -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace R5Global.Level
open R5Series
open R5Series.Figure (tierB)
open R5PointAnchor (code bare)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open BTBMS (Forest)
open TBMS.Native
open R5Translator (Translation EqualRank)
variable {s : GeneratedExpr} {x : Cut}

def Left (w : List ℕ) := Atom w ∧ w ≠ [1] ∧ w.getLast? ≠ some 2 ∧
  ¬ (Power.Can w ∧ Detect (Power.tag w) w)

def Right (f : Forest) := RawClean f ∧ (R4Validity.enc f).columns ≠ [.nil] ∧
  (R4Validity.enc f).columns.getLast? ≠ some (.snoc .nil 1 .nil) ∧ ¬ DetectB (tierB f) f

instance (w : List ℕ) : Decidable (Left w) := by unfold Left Atom;infer_instance
instance (f : Forest) : Decidable (Right f) := by unfold Right;infer_instance

theorem left (s : GeneratedExpr) : Power.Narrow s.val.val ↔ Left s.val.val := by
  rw [Power.Narrow,Closure.Core,global,Left]
  have u : (∀ t, s.val.val ≠ t ++ [2]) ↔ s.val.val.getLast? ≠ some 2 := by
    simp [Ne,List.getLast?_eq_some_iff]
  rw [u,and_assoc,and_assoc]

theorem last (a : Expr) : (∀ y : Expr, a ≠ y.snoc (bare 1)) ↔ a.columns.getLast? ≠ some (bare 1) := by
  cases a with
  | nil => simp [Expr.columns]
  | snoc a c => simp [Expr.columns]

theorem right (x : Cut) : Power.NarrowB x ↔ Right x.val.val := by
  rw [Power.NarrowB,Closure.CoreB,globalB,Right,clean,last,and_assoc,and_assoc];rfl

theorem match_test (r : EqualRank s.val.val x.val.val) : Left s.val.val ↔ Right x.val.val := by
  obtain ⟨t,y,e,f,g⟩ := r
  obtain rfl : t = s := Subtype.ext (Subtype.ext e)
  obtain rfl : y = x := Subtype.ext (Subtype.ext f)
  rw [← left,← right,Power.narrow_iff g]

theorem strictB : {x | Power.NarrowB x} ⊂ {x | Closure.CoreB x} := by
  refine ⟨fun _ h => h.1,fun h => ?_⟩
  obtain ⟨_,_,⟨s,x,e,_,q⟩⟩ := Power.result 0 0
  have w : s.val.val = (Power.lift (stamp 0)).1 := e
  have z := (Power.smaller 0)
  rw [← w] at z
  have k := h (a:=x) (by change Closure.CoreB x;rw [Closure.coreB_iff,← q,← Closure.core_iff];exact z.1)
  exact z.2 ((Power.narrow_iff q).mpr k)

theorem total (g : Translation) : Total (Power.run g) ↔
    ∀ s : GeneratedExpr, Left s.val.val → ∃ x, g.toOrdinary s.val.val = some x := by
  rw [Power.total_iff,Power.Solves];simp only [left]

theorem totalB (g : Translation) : Total (Power.run g) ↔
    ∀ x : Cut, Right x.val.val → ∃ s, g.toWeak x.val.val = some s := by
  rw [Power.total_back,Power.SolvesB];simp only [right]

end R5Global.Level
