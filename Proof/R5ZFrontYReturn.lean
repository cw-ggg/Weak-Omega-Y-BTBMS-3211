import R5ZFrontYReturnLocal
import R5ZFrontYReturnPrice
import R5ZCantorLiftFrontierSegments
import R5ZFrontBoundInduct

/-! The delayed test in §11.5, against the true earlier segment. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace R5ZFrontYReturn
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.Failure R5Z.Fee R5ZZoneYRun R5ZFrontGate
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (yFace bFace)
open R5ZFrontBound (Cut J)
open R5ZTipDepth (Machine limit)
open Weak (Word)
variable {H f : Weak.Word} {s t : Expr} {d : ℕ} {U : Weak.Word → Prop} {h : Option Weak.Word}

/-- Only maximal first-anchor entrances require a preimage.
    A final low child (or an exit) immediately after the root requires none. -/
def Entries (s : Expr) (P : Weak.Word → Prop) :=
  ∀ d, OY.LastReturn (code s) 2 (2+d) → SlotMax (code s) (2+d) 2 secondRow →
    Outer.Ceiling (code s) (2+d) secondRow →
    Written.LowEnd (code s) (2+d) (3+d) ∨ ∃ f, P f ∧ ∃ t : Expr, t.val = fullHead f ∧ Layout s t d

theorem Entries.map {P Q : Weak.Word → Prop} (a : Entries s P) (m : ∀ f, P f → Q f) : Entries s Q := by
  intro d l b c
  exact (a _ l b c).imp_right fun ⟨f,i,u⟩ => ⟨f,m f i,u⟩

theorem mapped {k : Option BTBMS.Forest} {k' : BTBMS.Forest → Option Weak.Word}
    (g : Segment bFace yFace (J bFace k) (J yFace h) k')
    (e : Entries s (fun f => ∃ x, J bFace k x ∧ k' x = some f)) : Entries s (J yFace h) := by
  apply e.map
  rintro f ⟨x,l,a⟩
  obtain ⟨_,b,z,_⟩ := g.out x l
  obtain rfl := Option.some.inj (a.symm.trans b)
  exact z

theorem earlier (a : Frontier.Earlier yRun yFace U H) (c : Cut yRun yFace U h)
    (m : J yFace h f) : f < H := by
  refine a f m.1 ?_
  intro x k
  cases h with
  | none => exact (k.fresh ((show ∀ z, Stable z → U z from c) _ k.live)).elim
  | some y =>
    have b : Frontier.First Stable U y := c
    rcases lt_trichotomy x y with l|rfl|l
    · exact (k.fresh (b.earlier _ k.live l)).elim
    · exact m.2 _ rfl
    exact (b.fresh (k.earlier _ b.live l)).elim

theorem empty (w : Written s H) (r : (code s) secondRow 2 (2+d))
    (e : Written.LowEnd (code s) (2+d) (3+d)) : ∀ j, ¬ (code s).Over 2 d j := by
  have m : Letter.Double [4] := ⟨[],rfl,by simp⟩
  obtain ⟨t,a,_⟩ := R5ZRenameY.expr m
  have n : len t = 3 := by rw [len,a];rfl
  have u := (Table.bound r).trans_eq (code_n _)
  exact (anchor_iff w r a m (.endAt 0 n (by omega) (by intro i l y;omega) e)).mpr (minimum w.shape)

theorem anchors (w : Written s H) (a : Frontier.Earlier yRun yFace U H) (c : Cut yRun yFace U h)
    (e : Entries s (J yFace h)) (p : OY.LastReturn (code s) 2 (2+d))
    (r : SlotMax (code s) (2+d) 2 secondRow) : ∀ j, ¬ (code s).Over 2 d j := by
  have u := ceiling (Fee.relative w.input.first) (code_order _) p r
  rcases e d p r u with z|⟨_,m,_,y,l⟩
  · exact empty w r.bit z
  exact (anchor_iff w r.bit y m.1.1.1.1 l).mpr (earlier a c m)

theorem visible_local (w : Written s H) : R5ZRenameY.Visible H ↔ Local (code s) 2 := by
  rw [← R5ZRenameY.permitted_iff (prepared w.shape),R5ZYZone.domain]
  constructor
  · rintro ⟨_,t,e,h⟩
    obtain rfl := Subtype.ext (e.trans w.eq.symm)
    exact h
  exact fun l => ⟨(prepared w.shape).shape,s,w.eq,l⟩

/-- With the physical entrances accounted for, the sibling and retreat checks
    are both sufficient and necessary. -/
theorem criterion (w : Written s H) (c : Cut yRun yFace U h) (e : Entries s (J yFace h))
    (a : Frontier.Earlier yRun yFace U H) : R5ZRenameY.Visible H ↔ Retreat s := by
  rw [visible_local w]
  exact ⟨necessary,fun r => (local_iff w r).mpr fun _ l => anchors w a c e l.last l.top⟩

theorem visible (w : Written s H) (c : Cut yRun yFace U h) (e : Entries s (J yFace h))
    (r : Retreat s) (a : Frontier.Earlier yRun yFace U H) : R5ZRenameY.Visible H :=
  (criterion w c e a).mpr r

theorem pending {z : BTBMS.Forest} (b : bFace.Fin z) (u : Tracks bFace yFace z H)
    (w : Written s H) (c : Cut yRun yFace U h) (e : Entries s (J yFace h)) (r : Retreat s) :
    Frontier.Pending yRun yFace U H := Frontier.pendingY b w.shape u (visible w c e r)

/-- Direct insertion at the BT-to-Y half of the frontier step. -/
theorem candidate {V : BTBMS.Forest → Prop} {z : BTBMS.Forest}
    {P : Machine BTBMS.Forest Weak.Word} {Q : Machine Weak.Word BTBMS.Forest}
    (p : Frontier.Paired bRun yRun bFace yFace P Q V U)
    (j : Frontier.First (bRun.Level bFace 0) V z)
    (trial : Frontier.Trial bRun yRun P V z H) (u : Tracks bFace yFace z H)
    (after : ∀ x, V x → ∀ y, R5ZTipDepth.limit bRun yRun P x = some y → y < H)
    (w : Written s H) (c : Cut yRun yFace U h) (e : Entries s (J yFace h)) (r : Retreat s) :
    Frontier.Candidate bRun yRun bFace yFace P V z H :=
  (finish w.shape trial u after).mpr (visible w c e r fun _ => paired p j w.shape u after)

variable {V : BTBMS.Forest → Prop} {z : BTBMS.Forest}
    {P : Machine BTBMS.Forest Weak.Word} {Q : Machine Weak.Word BTBMS.Forest}

/-- A witness is a result of a call that was actually requested on the BT side. -/
def Requested (P : Machine BTBMS.Forest Weak.Word) (z : BTBMS.Forest) (f : Weak.Word) :=
  ∃ x ∈ R5ZTipDepth.inner P z, R5ZTipDepth.limit bRun yRun P x = some f

/-- (11.8) supplies both licensing and the strict segment membership of each
    requested image, even if the Y side is exhausted. -/
theorem requested (p : Frontier.Paired bRun yRun bFace yFace P Q V U)
    (j : Frontier.First (bRun.Level bFace 0) V z) (a : R5ZTipDescent.Entry bFace P z)
    (e : Entries s (Requested P z)) : ∃ h, Cut yRun yFace U h ∧ Entries s (J yFace h) := by
  have c0 : ∃ h, Cut yRun yFace U h := by
    by_cases b : ∀ x, Stable x → U x
    · exact ⟨none,b⟩
    obtain ⟨x,i⟩ := Frontier.first (Frontier.well yRun (F:=yFace) R5ZHeadWF.wellY) b
    exact ⟨some x,i⟩
  obtain ⟨h,c⟩ := c0
  have b : Cut bRun bFace V (some z) := j
  have pair := (R5ZFrontLevel.native p.flip c b (Frontier.testsY c b) (Frontier.testsB c b)).1
  refine ⟨h,c,mapped pair.back (e.map ?_)⟩
  rintro f ⟨x,m,g⟩
  refine ⟨x,⟨(a x m).1,?_⟩,g⟩
  intro y i
  obtain rfl := (Option.some.inj i : z = y)
  exact (a x m).2

theorem pending_requested (p : Frontier.Paired bRun yRun bFace yFace P Q V U)
    (j : Frontier.First (bRun.Level bFace 0) V z) (a : R5ZTipDescent.Entry bFace P z)
    (u : Tracks bFace yFace z H) (w : Written s H) (e : Entries s (Requested P z)) (r : Retreat s) :
    Frontier.Pending yRun yFace U H := by
  obtain ⟨_,c,k⟩ := requested p j a e
  exact pending j.live.fin u w c k r

/-- The target does not have to be known real at the time of the forest comparison. -/
theorem step {l : Frontier.Trees BTBMS.Forest} {b : Frontier.Trees Weak.Word}
    (p : Frontier.Paired bRun yRun bFace yFace P Q V U)
    (j : Frontier.First (bRun.Level bFace 0) V z) (a : R5ZTipDescent.Entry bFace P z)
    (t : Frontier.Trace bRun yRun P z H l b) (u : Tracks bFace yFace z H)
    (w : Written s H) (e : Entries s (Requested P z)) (r : Retreat s)
    (cmp : ∀ x, V x → ∀ y l' b', Frontier.Trace bRun yRun P x y l' b' →
      Frontier.Compared x z y H l' l b' b) : Frontier.Candidate bRun yRun bFace yFace P V z H := by
  have q : Frontier.LocalStep bRun yRun bFace yFace P V U z H l b :=
    ⟨a,t,u,pending_requested p j a u w e r,cmp⟩
  exact q.candidate R5ZTipDepth.liftB R5ZTipDescent.ordinary R5ZTipDepth.crownB p j

end R5ZFrontYReturn
