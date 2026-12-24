import R5WRenderOrder
set_option autoImplicit false
set_option maxHeartbeats 1600000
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
variable {d : TextOrder R H A} {p : Parts H A B} (c : Complete R d p) (s : Scale R d K)

def injectHead (w : Head H A) : Item H A :=
  w.map fun v => toLex (toLex (R.zero,(ofLex v).1),(ofLex v).2)

theorem inject_mono : StrictMono (injectHead R (H := H) (A := A)) := by
  intro i j h
  cases i using WithBot.recBotCoe <;> cases j using WithBot.recBotCoe <;>
    simp [injectHead,Prod.Lex.lt_iff] at h ⊢
  exact h

variable {R}
include c in
theorem cut_eq (x : Old V) (k : Num V) : topRow R d (x,.cut k) =
    injectHead R ∘ R5WKeys.suffix R H p.height x k := by
  funext i
  simp only [topRow,existsAt,comp_apply,R5WKeys.suffix,R5WKeys.cell,c.top]
  by_cases h : R5WInternal.add R k i < lengthAt R H x <;> simp only [h,if_true,if_false] <;> rfl

include c in
theorem cut_lt (x y : Old V) (i j : Num V) :
    s.value (x,.cut i) < s.value (y,.cut j) ↔ Before (R5WKeys.suffix R H p.height x i)
      (R5WKeys.suffix R H p.height y j) (p.body x) (p.body y) := by
  have e := inject_mono (A := A) (H := H) R
  have eq (u v : Num V → Head H A) : injectHead R ∘ u = injectHead R ∘ v ↔ u = v :=
    ⟨fun l => funext fun z => e.injective (congrFun l z),fun l => by rw [l]⟩
  rw [s.lt,cut_eq c,cut_eq c,eq,Before,c.below]
  simp only [Diff,comp_apply,e.lt_iff_lt,e.injective.eq_iff]
  rfl

include c in
theorem keys (names : BareRun.Named H) : ∃ k : Keys V (WithBot K), R5WKeys.Reads R p k ∧
    (∀ x i, k.value x i = ↑(s.value (x,.cut i))) ∧ Safe.LocalKey H k := by
  let key := fun x i => (↑(s.value (x,.cut i)) : WithBot K)
  have f (x y i j) : key x i < key y j ↔ Before (R5WKeys.suffix R H p.height x i)
      (R5WKeys.suffix R H p.height y j) (p.body x) (p.body y) := WithBot.coe_lt_coe.trans (cut_lt c s ..)
  have x : Term H {old} (old (V := V)) := .inl rfl
  let Z := ((Old V × Num V) × Old V) × Num V
  have test := (before_test R names p (x := fun z : Z => z.1.1.1) (y := fun z => z.1.2)
    (i := fun z => z.1.1.2) (j := Prod.snd) (((x.fst nat).fst old).fst nat) ((Term.snd H _ _).fst _)
    (Eval.number H (((Term.snd H _ _).fst _).fst _)) (Eval.number H (Term.snd H _ _)))
  refine ⟨⟨key,?_⟩,⟨f⟩,fun _ _ => rfl,?_⟩
  · exact (test.congr (Q := fun z => key z.1.1.1 z.1.1.2 < key z.1.2 z.2) fun _ => (f ..).symm).forget
  exact test.congr fun _ => (f ..).symm
end
end R5WRender
