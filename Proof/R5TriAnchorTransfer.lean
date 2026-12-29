import R5TriAnchor
import OneYTruth.BareGap.Exact
import OneYTruth.OmegaPTO

/-! 只定位 L 所需的两项局部条件。不规定层号之间的对应。 -/
set_option autoImplicit false
namespace R5TriAnchor
open BTBMS BTBMS.Closure OneY.Numeric OneY.PairPTO OmegaY.PTO.Gap Ordinal

def u (n : ℕ) : Forest := .node [[], List.replicate (n+1) (0,.node [[bare 1,bare 1]])]

theorem anchor_step (n : ℕ) : expand anchor n = some (u n) := by
  have h : tailLayer anchor = 1 := by simp [anchor, l, bare, tailLayer, tailLayerCols,
    tailLayerCol, Tree.empty]
  rw [BTBMS.expand, h]
  change some (expandSpecial n 1 anchor) = _
  rw [u, List.replicate_succ]
  rfl

abbrev Below := {x : BTBMS.Std // x.val < anchor}
abbrev edge : Below → Below → Prop := Subrel BTBMS.Std.lt (fun x => x.val < anchor)

def stage (n : ℕ) : Below :=
  ⟨⟨u n, .expand n (paths 0).1 (anchor_step n)⟩, expand_lt (by decide)
    (std_inL (paths 0).1).1 (std_inL (paths 0).1).2.1 (anchor_step n)⟩

theorem stages (x : Below) : ∃ n, ∀ m, n < m → edge x (stage m) := by
  obtain ⟨n, y, eq, le, _⟩ := cofinal x.val.property (std_inL (paths 0).1) x.property
  refine ⟨n, fun m l => le.trans_lt ?_⟩
  exact expand_strictMono (std_inL (paths 0).1) (by decide) (by decide) l eq (anchor_step m)

def Present (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ Q : Declared.Order, Thin.Bare.proves (Thin.Bare.plus k) Q ∧
    Nonempty ((Subrel edge (fun x => edge x (stage n))) ↪r
      (fun a b : {i // Descent.inside ACA.standard Q.dom i} => ACA.standard Q.rel a.val b.val))

def Covers (R : ZeroY.Expr → Below → Prop) : Prop :=
  ∀ {s t x}, R s x → Step t s → ∃ y, edge y x ∧ R t y

variable [wo : IsWellOrder Below edge]

theorem upper (h : ∀ n, ∃ m, n < m ∧ Present m) : type edge ≤ OmegaY.PTO.b 2 := by
  rw [OmegaY.PTO.rank_calibration.2]
  apply le_of_forall_lt
  intro o ho
  obtain ⟨x, rfl⟩ := typein_surj edge ho
  obtain ⟨n, hn⟩ := stages x
  obtain ⟨m, mn, k, pos, Q, pr, sub⟩ := h n
  have budget := (Thin.Bare.global_strict pos pr).trans (rho_lt_alpha (seedWord _))
  apply ((typein_lt_typein edge).mpr (hn _ mn)).trans
  apply lt_of_le_of_lt _ budget
  let f := PrincipalSeg.ofElement edge (stage m)
  letI := f.toRelEmbedding.isWellOrder
  letI := Q.wo
  change typein edge f.top ≤ Q.otp
  rw [typein_top f]
  exact type_le_iff'.mpr sub

include wo in
theorem Covers.descent {R : ZeroY.Expr → Below → Prop} (h : Covers R) {s t x}
    (a : R s x) (l : StrictDescent t s) : ∃ y, edge y x ∧ R t y := by
  induction l using Relation.TransGen.head_induction_on with
  | single b => exact h a b
  | head b _ ih =>
    obtain ⟨z, zx, rz⟩ := ih
    obtain ⟨y, yz, ry⟩ := h rz b
    exact ⟨y, _root_.trans yz zx, ry⟩

theorem Covers.bound {R : ZeroY.Expr → Below → Prop} (h : Covers R) (x : Below)
    (s : GeneratedExpr) (a : R s.val x) : rho s ≤ typein edge x := by
  induction x using wo.wf.induction generalizing s with
  | h x ih =>
    apply le_of_forall_lt
    intro o l
    obtain ⟨t, rfl, d⟩ := below_rho l
    obtain ⟨y, yx, t'⟩ := h.descent a d
    exact (ih y yx t t').trans_lt ((typein_lt_typein edge).mpr yx)

theorem lower (h : ∀ n, ∃ m, n < m ∧ ∃ R, Covers R ∧ ∃ x, R (seedWord m).val x) :
    OmegaY.PTO.b 2 ≤ type edge := by
  rw [OmegaY.PTO.rank_calibration.2]
  apply (alpha_lub 0).2
  rintro _ ⟨n, rfl⟩
  obtain ⟨m, l, _, c, x, a⟩ := h n
  exact ((seedRank_strict l).trans_le (c.bound x (seedWord m) a)).le.trans (typein_lt_type _ _).le

end R5TriAnchor
