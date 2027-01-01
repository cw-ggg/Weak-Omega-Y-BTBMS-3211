import R5ZNativeSum
import R5ZJoint
/-! 主稿 (1.1)。在原生良序上，每一个已经双向封闭的初段都逐项等秩。 -/
set_option autoImplicit false
namespace R5Z.Joint
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (Before rho)
open R5WReselectReview (Cut below)
open R5TriProbe (R position)
open R5Translator (EqualRank)
open BTBMS (Forest)
open Ordinal

variable {S : System (List ℕ) Forest} {P : Graph (List ℕ) Forest}

structure Native (S : System (List ℕ) Forest) : Prop where
  weak : ∀ w, S.A.legal w ↔ Sum.Y w
  ordinary : ∀ x, S.B.legal x ↔ Sum.B x

theorem lowerB (x : Cut) {a : Ordinal.{0}} (h : a < R x) :
    ∃ v : Cut, R v = a ∧ v.val.val < x.val.val := by
  letI := R5WEqualityWindow.orderF
  rw [position] at h
  let p := h.trans (typein_lt_type below x)
  exact ⟨enum below ⟨a,p⟩,(position _).trans (typein_enum below p),
    (typein_lt_typein below).mp ((typein_enum below p).trans_lt h)⟩

theorem cut_less (v x : Cut) : R v < R x ↔ v.val.val < x.val.val := by
  letI := R5WEqualityWindow.orderF
  rw [position,position]; exact typein_lt_typein below

theorem native_segment (n : Native S) (p : Segment S P) (s : GeneratedExpr) (x : Cut)
    (w : P s.val.val x.val.val) : rho s = R x := by
  induction s using WellFounded.induction (IsWellFounded.wf (r:=Before)) generalizing x with
  | h s ih =>
    apply le_antisymm
    · apply le_of_not_gt
      intro h
      obtain ⟨u,e,_⟩ := OmegaY.PTO.below h
      have l : u.val.val < s.val.val := (R5Global.less _ _).mp (e.trans_lt h)
      obtain ⟨v,j⟩ := p.lowerA w ((n.weak _).mpr ⟨u,rfl⟩) l
      obtain ⟨v,rfl⟩ := (n.ordinary _).mp (p.realized j).b
      exact ((cut_less v x).mpr ((p.order j w).mp l)).ne ((ih u l v j).symm.trans e)
    apply le_of_not_gt
    intro h
    obtain ⟨v,e,l⟩ := lowerB x h
    obtain ⟨u,j⟩ := p.lowerB w ((n.ordinary _).mpr ⟨v,rfl⟩) l
    obtain ⟨u,rfl⟩ := (n.weak _).mp (p.realized j).a
    have t := (p.order j w).mpr l
    exact ((R5Global.less _ _).mpr t).ne ((ih u t v j).trans e)

theorem native_equal (n : Native S) {s : List ℕ} {x : Forest} (w : paired S s x) : EqualRank s x := by
  have p := maximal S
  obtain ⟨u,rfl⟩ := (n.weak _).mp (p.realized w).a
  obtain ⟨v,rfl⟩ := (n.ordinary _).mp (p.realized w).b
  exact ⟨u,v,rfl,rfl,native_segment n p u v w⟩

theorem native_iff (n : Native S) (law : Laws S) (s : List ℕ) (x : Forest) :
    (Sum.Y s ∧ S.forward.Runs s x ↔ EqualRank s x) ∧
    (Sum.B x ∧ S.backward.Runs x s ↔ EqualRank s x) := by
  have a : Sum.Y s ∧ S.forward.Runs s x ↔ EqualRank s x := by
    refine ⟨fun ⟨e,k⟩ => native_equal n (on_left law ((n.weak _).mpr e) k),fun h => ?_⟩
    have h0 := h
    obtain ⟨u,_,q,_⟩ := h0
    have e : Sum.Y s := ⟨u,q⟩
    obtain ⟨v,w⟩ := full_left law ((n.weak _).mpr e)
    have t : v = x := ((native_equal n w).identify h).mp rfl
    exact ⟨e,t ▸ ((maximal S).realized w).f⟩
  exact ⟨a,by rw [← a,← n.weak,← n.ordinary, inverse law]⟩

end R5Z.Joint
