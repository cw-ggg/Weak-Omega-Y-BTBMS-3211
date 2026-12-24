import R5WRenderAudit
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace R5WRender
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool R5WFreeze R5WChanges R5WKeys Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A B K : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder A] [LinearOrder B] [LinearOrder K]
variable {m : ℕ} {D : R5WCode.Decoder m} {x : Old V} {a b i j w v : Num V}

def BoundAt (H : HeadData V) (x : Old V) (p : Num V) :=
  originAt R H x < p ∨ ∃ a, remembered R H x p a

def Clean (H : HeadData V) (x : Old V) (s : Num V) :=
  ∀ i < len R s, R.left (get R s i) = R.S R.one → BoundAt R H x (R.right (get R s i))

abbrev Valid (H : HeadData V) (x : Old V) (a : Num V) := Clean R H x (expr R a)

theorem domain (names : BareRun.Named H) (x : Old V) : Def H {nat} (Valid R H x) := by
  have t : Term H {nat} (nat (V := V)) := .inl rfl
  have f := apply_test R names word_pr (Eval.number H (a := id) t)
  have i := Eval.number H (a := Prod.snd) (Term.snd H {nat (V := V)} nat)
  have w := get_test R names (f.fst nat) i
  have p := apply_test R names Raw.PR.id.right w
  have a := lt_test R names i (apply_test R names (len_pr Raw.PR.id) (f.fst nat))
  have h := Eval.num_eq (apply_test R names Raw.PR.id.left w) (Eval.constant H (R.S R.one))
  have l := lt_test R names (Eval.constant H (originAt R H x)) p
  have b := remembered_test R names (x := fun _ => x) (a := Prod.snd) (Term.const H (.old x.property))
    (p.fst mark) (Term.snd H _ _)
  exact (a.imp (h.imp (l.or (b.ex (Safe.marks H))))).all (numbers H)

variable {R}
theorem Clean.contains (s : Clean R H x a) (h : Contains R a w) (l : R.left w = R.S R.one) :
    BoundAt R H x (R.right w) := by
  obtain ⟨i,t,rfl⟩ := h
  exact s i t l

theorem Clean.part (s : Clean R H x a) (h : Includes R a b) : Clean R H x b :=
  fun _ l => s.contains (h _ l)

variable (laws : Laws R D)
include laws

theorem nested (s : Valid R H x a) (l : i < len R a) (e : j < len R (get R a i)) :
    let w := get R (get R a i) j
    BoundAt R H x (R.left w) ∧ Valid R H x (R.right w) := by
  have h := Clean.part s ((laws a a a).1.1 _ l)
  obtain ⟨f,g⟩ := (laws (get R a i) a a).1.2.1 _ e
  exact ⟨by simpa only [R.right_pair] using h.contains f (R.left_pair ..),h.part g⟩

omit laws

theorem BoundAt.supported (q : BoundAt R H x i) : supported R H x (originAt R H x) i := by
  rcases q with l|⟨a,p,e,h⟩
  · exact .inl l
  exact .inr (.inr ⟨a,p,e.symm,h⟩)

theorem BoundAt.label (q : BoundAt R H x i) (u : i ≤ originAt R H x) :
    lookup R H x i = ↑(ink R H x i) := by
  obtain ⟨a,p,e,l⟩ := q.resolve_left u.not_gt
  rw [ink_eq R (show remembered R H x i a from ⟨p,e,l⟩),← e,here R l]
end
end R5WRender
