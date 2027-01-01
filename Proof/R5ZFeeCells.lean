import R5ZFeeReopen
/-! 私段比较只需逐份低片。相同副列的末款允许弱号，只在此前各真片及各价相同时检查。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure
noncomputable section
variable {γ β ν : Type} [LinearOrder γ] [LinearOrder β] [LinearOrder ν]
  {s t : Material γ β ν} {U V : List (Heavy γ β ν)} {L R : List ν}

abbrev Cell (γ β ν : Type) := Lex (ν ⊕ Heavy γ β ν)
def plain (a : ν) : Cell γ β ν := toLex (.inl a)
def tree (a : Heavy γ β ν) : Cell γ β ν := toLex (.inr a)
def cells (s : Material γ β ν) : List (Cell γ β ν) :=
  (ofLex s).1.map tree ++ (ofLex s).2.map plain

theorem heavy_rises (v : U < V) (L R : List ν) :
    U.map tree ++ L.map plain < V.map tree ++ R.map plain := by
  induction U generalizing V with
  | nil =>
    cases V with
    | nil => exact (lt_irrefl _ v).elim
    | cons b V =>
      cases L with
      | nil => exact List.Lex.nil
      | cons a L => exact List.Lex.rel (Sum.Lex.inl_lt_inr a b)
  | cons a U ih =>
    cases V with
    | nil => exact (List.not_lt_nil _ v).elim
    | cons b V =>
      rcases List.cons_lt_cons_iff.mp v with e|⟨rfl,f⟩
      · exact List.Lex.rel (Sum.Lex.inr_lt_inr_iff.mpr e)
      exact List.Lex.cons (ih f)

theorem cells_strict : StrictMono (cells (γ:=γ) (β:=β) (ν:=ν)) := by
  intro s t l
  rw [cells,cells]
  rcases Prod.Lex.lt_iff.mp l with e|⟨e,f⟩
  · exact heavy_rises e _ _
  rw [e]
  have u : StrictMono (plain (γ:=γ) (β:=β) (ν:=ν)) := fun _ _ t => Sum.Lex.inl_lt_inl_iff.mpr t
  exact List.Lex.append_left _ (FeeStar.list_strict u f) _

variable {α δ : Type} [LinearOrder α] [LinearOrder δ]
  {A B : List α} {X Y : List δ}

/-- 各自按一份副列取一个价。只有在相同前缀后才问当前这一份，
    普通尾只问一个幂指数，重片只问首树和该份剩余低片。 -/
structure Matched (A B : List α) (X Y : List δ) : Prop where
  left : A.length = X.length
  right : B.length = Y.length
  localAt : ∀ i (a : i < A.length) (b : i < B.length), A.take i = B.take i → X.take i = Y.take i →
    (A[i] = B[i] → X[i]'(left ▸ a) ≤ Y[i]'(right ▸ b)) ∧
    (A[i] < B[i] → X[i]'(left ▸ a) < Y[i]'(right ▸ b))

theorem Matched.shift {a : α} {x : δ} (k : Matched (a::A) (a::B) (x::X) (x::Y)) :
    Matched A B X Y := by
  refine ⟨Nat.succ.inj k.left,Nat.succ.inj k.right,?_⟩
  intro i h l t y
  exact k.localAt (i+1) (Nat.succ_lt_succ h) (Nat.succ_lt_succ l) (by simp [t]) (by simp [y])

theorem Matched.compare (k : Matched A B X Y) (e : A ≤ B) : X < Y ∨ X = Y ∧ A = B := by
  induction A generalizing B X Y with
  | nil =>
    have r : X = [] := List.length_eq_zero_iff.mp k.left.symm
    subst X
    cases Y with
    | nil => exact .inr ⟨rfl,(List.length_eq_zero_iff.mp k.right).symm⟩
    | cons => exact .inl List.Lex.nil
  | cons a A ih =>
    cases B with
    | nil => exact ((List.nil_lt_cons a A).not_ge e).elim
    | cons b B =>
      cases X with
      | nil => have := k.left;simp at this
      | cons x X =>
        cases Y with
        | nil => have := k.right;simp at this
        | cons y Y =>
          obtain ⟨h,g⟩ := k.localAt 0 (by simp) (by simp) rfl rfl
          rcases consLe.mp e with f|⟨rfl,w⟩
          · exact .inl (List.Lex.rel (g f))
          rcases (show x ≤ y from h rfl).lt_or_eq with z|rfl
          · exact .inl (List.Lex.rel z)
          rcases ih k.shift w with l|⟨rfl,rfl⟩
          · exact .inl (List.Lex.cons l)
          exact .inr ⟨rfl,rfl⟩

variable [OrderBot β] [OrderBot ν]
theorem Matched.prices (k : Matched A B (cells s) (cells t)) (l : Legal s) (v : A ≤ B) :
    bill s < bill t ∨ bill s = bill t ∧ A = B := by
  rcases k.compare v with y|⟨y,z⟩
  · exact .inl (bill_strict l (cells_strict.lt_iff_lt.mp y))
  exact .inr ⟨congrArg bill (cells_strict.injective y),z⟩
end
end R5Z.Fee.Pieces
