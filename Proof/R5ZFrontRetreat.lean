import R5ZFrontRetreatTrial

/-! §11.5. Feed actual sibling and local payments into the frontier test. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZFrontRetreat
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.Failure R5Z.Failure.FeeStar R5Z.Outer R5Z.Fee
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (yFace bFace)
open R5ZTipDepth (Machine)
open R5ZFrontYReturn (Live Written Requested Entries)
variable {s : Expr} {H : Weak.Word}

/-- At a public high return there are two separate ways of paying: same-column
    attachments, or the four charged intervals and the old prefix budget. -/
structure Payments (s : Expr) : Prop where
  groups : Neighbours (code s)
  charges : Positive.EqualSorted (code s)
  ordinary : ∀ ⦃q d g⦄, Live (code s) q d g → 2 < q →
    g ≤ secondRow ∨ ¬ publicAt (code s) q → LocalRows (code s) q d
  publicRows : ∀ ⦃q d g⦄, Live (code s) q d g → secondRow < g → publicAt (code s) q →
    LocalRows (code s) q d ∨ ∀ ⦃j⦄, FirstFrom (code s) 2 q d j →
      ∀ ⦃a b n⦄, ActualTrial s a b q d j g n → TrialRows (code s) (code a) (code b) q d j

theorem retreat (w : Written s H) (p : Payments s) : R5ZFrontYReturn.Retreat s := by
  have y := relative w.input.first
  have o := code_order s
  have ord := ordered y o p.groups p.charges
  refine ⟨ord,fun ⦃_ _ _⦄ l t k => paid_bound y o ord l (p.ordinary l t (.inl k)),?_,?_⟩
  · intro q d g l _ k
    have v := l.base.lt_of_ne fun e => k (.inl e.symm)
    exact paid_bound y o ord l (p.ordinary l v (.inr k))
  intro q d g l t u
  rcases p.publicRows l t u with a|a
  · exact .inl (paid_bound y o ord l a)
  exact .inr fun ⦃_⦄ f _ ⦃_ _ _⦄ b => bills y f l.top t b (a f b)

variable {V : BTBMS.Forest → Prop} {U : Weak.Word → Prop} {z : BTBMS.Forest}
  {P : Machine BTBMS.Forest Weak.Word} {Q : Machine Weak.Word BTBMS.Forest}

theorem pending_requested (p : Frontier.Paired bRun yRun bFace yFace P Q V U)
    (j : Frontier.First (bRun.Level bFace 0) V z) (a : R5ZTipDescent.Entry bFace P z)
    (u : Tracks bFace yFace z H) (w : Written s H) (e : Entries s (Requested P z)) (c : Payments s) :
    Frontier.Pending yRun yFace U H :=
  R5ZFrontYReturn.pending_requested p j a u w e (retreat w c)

theorem step {l : Frontier.Trees BTBMS.Forest} {b : Frontier.Trees Weak.Word}
    (p : Frontier.Paired bRun yRun bFace yFace P Q V U)
    (j : Frontier.First (bRun.Level bFace 0) V z) (a : R5ZTipDescent.Entry bFace P z)
    (t : Frontier.Trace bRun yRun P z H l b) (u : Tracks bFace yFace z H)
    (w : Written s H) (e : Entries s (Requested P z)) (c : Payments s)
    (cmp : ∀ x, V x → ∀ y l' b', Frontier.Trace bRun yRun P x y l' b' →
      Frontier.Compared x z y H l' l b' b) : Frontier.Candidate bRun yRun bFace yFace P V z H :=
  R5ZFrontYReturn.step p j a t u w e (retreat w c) cmp
end R5ZFrontRetreat
