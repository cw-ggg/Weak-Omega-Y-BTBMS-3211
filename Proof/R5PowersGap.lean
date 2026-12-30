import R5PowersGlobal
/-! 双侧严格开区间在主项上的完全逆解。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Global.Layers.Powers
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index unit pullB)
open R5Series.Figure.Gate.Fall (four raise powerB undoY unpower)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY massY massB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal OneY.PairPTO
open scoped Ordinal
open Beyond (Inner up strip Check)
variable {K : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
variable {o v : Ordinal.{0}}
open R5Series.Figure.Gate.Zero (Clean)
variable {i : Key} {a : Ordinal.{0}}

theorem Basis.top (b : Basis K p) : Index K (four p) := by
  obtain ⟨s,x,t,y,rfl,_,d⟩ := b
  refine ⟨_,_,d.eq,by rw [d.rank];exact d.start.info.1.trans (epsilonAbove_lt _),?_⟩
  have l : R5PointAnchor.Live (R5PointAnchor.code y) := ⟨_,_,_,_,d.col⟩
  have e := congrArg iSup (funext d.equal)
  rw [← core,d.over.slice.rank,wt_limit d.mark.peak d.over.size le_rfl,e,R5PointAnchor.rank_limit l]

def Span (i : Key) (K : ℕ) (w : List ℕ) := (key i K).1 < w ∧ w < (four (key i K)).1

def SpanB (i : Key) (K : ℕ) (f : Forest) := (key i K).2 < f ∧ f < (four (key i K)).2

instance (i : Key) (K : ℕ) (w : List ℕ) : Decidable (Span i K w) := by unfold Span;infer_instance
instance (i : Key) (K : ℕ) (f : Forest) : Decidable (SpanB i K f) := by unfold SpanB;infer_instance

theorem span_iff (m : Index K p) : Span i K p.1 ↔ SpanB i K p.2 := by
  rw [Span,SpanB,(cert i K).inner.1.1.lt m,m.lt (cert i K).top]

theorem span_rank (h : AtKey i K a) (d : Index K (raw s x)) : Span i K s.val.val ↔
    a < R x ∧ R x < epsilonAbove a := by
  obtain ⟨t,y,u,z,b,_,c⟩ := cert i K
  obtain ⟨v,r,rfl⟩ := h
  obtain rfl : y = v := Subtype.ext (Subtype.ext ((congrArg Prod.snd b.symm).trans r))
  change Span i K (raw s x).1 ↔ _
  rw [span_iff (i:=i) d,SpanB,b,c.eq,← c.rank]
  exact and_congr (Figure.Nest.rank_lt _ _).symm (Figure.Nest.rank_lt _ _).symm

theorem projected (d : Inner K q) (l : q.2 < (four (key i K)).2) :
    Span i K (raise (key i K) q).1 := by
  rw [span_iff ((cert i K).join d l).1.1,SpanB]
  obtain ⟨s,x,t,y,b,_,c⟩ := cert i K
  obtain ⟨u,z,rfl,_⟩ := Figure.Gate.Zero.real d.1
  rw [b,c.eq] at l ⊢
  obtain ⟨v,w,e,_,m,h⟩ := c.local_rank d.1.1 ((Figure.Nest.rank_lt _ _).mpr l)
  rw [e];refine ⟨(Figure.Nest.rank_lt _ _).mp ?_,(Figure.Nest.rank_lt _ _).mp h⟩
  rw [m];simpa using (isNormal_mul_right c.start.info.1).strictMono
    ((isNormal_opow one_lt_omega0).strictMono d.1.1.info.1)

theorem inside (m : Inner K p) (u : Clean p.1) (l : Span i K p.1) :
    ∃ q, Inner K q ∧ q.2 < (four (key i K)).2 ∧ p = raise (key i K) q := by
  obtain ⟨s,x,rfl,_⟩ := Figure.Gate.Zero.real m.1
  obtain ⟨t,y,v,z,b,_,c⟩ := cert i K
  have h : AtKey i K (R y) := ⟨y,congrArg Prod.snd b,rfl⟩
  obtain ⟨r,k⟩ := (span_rank h m.1.1).mp l
  obtain ⟨d,a,e⟩ := factor h r.le ((Figure.Gate.Zero.principal_iff m.1).mp u)
  have j : 0 < d := by
    refine lt_of_le_of_ne zero_le ?_;intro f;rw [← f,opow_zero,mul_one] at e;exact r.ne e
  have f := a.trans_lt ((log_le_self _ _).trans_lt k)
  have n := f.trans_le h.bounds.2.2
  obtain ⟨w,o,rfl,g⟩ := Short.exists K j (n.trans (Higher.aboveJ K))
  have t := f.trans_eq c.rank.symm
  obtain ⟨y',x',q,i',v',_⟩ := c.local_rank g.1 t
  obtain rfl := Figure.Gate.Anchor.eq_rank (v'.trans e)
  refine ⟨_,(Beyond.inner g).mpr n,?_,?_⟩
  · rw [b,c.eq];exact (Figure.Nest.rank_lt _ _).mp t
  rw [b,q];exact Prod.ext ((m.1.1.equal i').mpr rfl) rfl

namespace Global
open Power (Can)
open Beyond (Visible)

instance keyAll (P : Key → Prop) [DecidablePred P] : Decidable (∀ i, P i) :=
  decidable_of_iff (P .one ∧ P .eight ∧ P .nine) (by
    refine ⟨fun h i => ?_,fun h => ⟨h _,h _,h _⟩⟩
    cases i
    · exact h.1
    · exact h.2.1
    exact h.2.2)

def Left (w : List ℕ) := Beyond.Left w ∧ (Can w → ∀ i, ¬ Span i (tag w) w)

def Right (f : Forest) := Beyond.Right f ∧ (Visible f → ∀ i, ¬ SpanB i (tierB f) (unplace f))

instance (w : List ℕ) : Decidable (Left w) := by unfold Left;infer_instance
instance (f : Forest) : Decidable (Right f) := by unfold Right Visible;infer_instance

theorem agree (e : rho s = R x) : Left s.val.val ↔ Right x.val.val := by
  rw [Left,Right,← Beyond.left,← Beyond.right e,← Beyond.visible e]
  apply and_congr_right;intro h
  apply forall_congr';intro a
  obtain ⟨d,m⟩ := Beyond.extract (p:=raw s x) ⟨_,_,rfl,rfl,e⟩ (Beyond.checked_rest h.1 a)
  have v : tierB x.val.val = tag s.val.val := by
    change tierB (raw s x).2 = _
    exact (congrArg tierB (congrArg Prod.snd m)).trans (Beyond.lift_up d).2.2.2
  rw [v];exact forall_congr' (fun _ => (span_iff d.1.1).not)

theorem excluded (d : Inner K q) (l : q.2 < (four (key i K)).2) :
    ¬ Left (Beyond.up K (raise (key i K) q)).1 := by
  have v := (Beyond.lift_up ((cert i K).join d l)).2
  intro h
  have b := h.2 (by unfold Can;rw [Beyond.up,v.2.1];exact v.1.1) i
  rw [Beyond.up,v.2.1] at b;exact b (projected d l)
end Global
end R5Global.Layers.Powers
