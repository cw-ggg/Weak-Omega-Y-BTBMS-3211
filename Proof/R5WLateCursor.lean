import R5WLateCompare
set_option autoImplicit false
set_option maxHeartbeats 160000
namespace R5WLate
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local HeadClock R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open R5WArrivals R5WChart R5WSelection
open R5WFreeze (Keys label)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A B K : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V)) (D : R5WCode.Decoder n)
  [LinearOrder A] [LinearOrder B] [LinearOrder K] {H : HeadData V}
  (N : BareRun.Named H) (P : R5WKeys.Parts H A B) {k : Keys V K}
  {r x y : X → Old V} {i : X → Num V} {b : Bool} {a : X → O H}

theorem cursor_key (key : R5WFreeze.Safe.LocalKey H k)
    (p : Term H Γ (old ∘ x)) (q : Term H Γ (old ∘ y))
    (u : Term H Γ (old ∘ r)) (v : Term H Γ (nat ∘ i)) : Def H Γ (fun z =>
    k.value (x z) (cursor R D N P (x z) (r z) (i z) b) <
    k.value (y z) (cursor R D N P (y z) (r z) (i z) b)) := by
  have d := cursor_def R D N P (x := x) (y := r) (j := i) p u v b
  have f := cursor_def R D N P (x := y) (y := r) (j := i) q u v b
  refine d.bind (numbers H) (S := fun z => k.value (x z.1) z.2 <
    k.value (y z.1) (cursor R D N P (y z.1) (r z.1) (i z.1) b)) ?_
  refine (f.fst nat).bind (numbers H)
    (S := fun z => k.value (x z.1.1) z.1.2 < k.value (y z.1.1) z.2) ?_
  apply Def.comp key (fun z : (X × Num V) × Num V => (((x z.1.1,z.1.2),y z.1.1),z.2))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨_,rfl|⟨⟨j,h⟩,rfl⟩⟩,rfl⟩⟩,rfl⟩)
  · exact Term.snd H _ _
  · exact (q.fst _).fst _
  · exact (Term.snd H _ _).fst _
  obtain rfl : j = old := h
  exact (p.fst _).fst _

theorem cursor_name (p : Term H Γ (old ∘ x)) (q : Term H Γ (HullTriangle.mark ∘ a))
    (u : Term H Γ (old ∘ r)) (v : Term H Γ (nat ∘ i)) : Def H Γ (fun z =>
    label R H (x z) (cursor R D N P (x z) (r z) (i z) b) = ↑(a z)) := by
  have d := cursor_def R D N P (x := x) (y := r) (j := i) p u v b
  refine d.bind (numbers H) (S := fun z => label R H (x z.1) z.2 = ↑(a z.1)) ?_
  exact (R5WFreeze.Safe.consult_def R N (u := x ∘ Prod.fst) (t := Prod.snd) (d := a ∘ Prod.fst)
    (p.fst _) (Term.snd H _ _) (q.fst _)).congr fun _ => (R5WFreeze.label_iff R).symm

variable {Y : Rows M.toHeadData} {F : Source M.toHeadData n Y.Occ} {t : Event F}
  (T : Route F t) (names : BareRun.Named M.toHeadData) (P' : R5WKeys.Parts M.toHeadData A B)

def position (z x : Old V) :=
  cursor R D names P' x (T.pick z).1.val.1 (T.pick z).1.val.2 (T.pick z).2

local notation "pos₀" => position R D T names P'

theorem key_test (key : R5WFreeze.Safe.LocalKey M.toHeadData k) :
    Test M.toHeadData (up (up {old} old) old) (fun z =>
      k.value z.1.2 (pos₀ z.1.1 z.1.2) < k.value z.2 (pos₀ z.1.1 z.2)) := by
  let H := M.toHeadData
  have w : Var {old} (old (V := V)) := rfl
  let c := ((ctx names (objects H)).extend (objects H)).extend (objects H)
  unfold position
  refine T.bind (z := fun z : (Old V × Old V) × Old V => z.1.1) c ((w.fst _).fst _)
    (fun z r i b => k.value z.1.2 (cursor R D names P' z.1.2 r i b) <
      k.value z.2 (cursor R D names P' z.2 r i b)) ?_
  intro Z Δ _ π m r p i u b
  exact Test.ofDef (cursor_key (Γ := Δ) (k := k) R D names P' (r := r) (i := i) (b := b)
    (x := fun z => (π z).1.2) (y := fun z => (π z).2) key
    ((m.var ((Var.snd _ _).fst _)).term H) ((m.var (Var.snd _ _)).term H) (p.term H) (u.term H))

theorem name_test : Test M.toHeadData (up (up {old} old) (HullTriangle.mark (H := M.toHeadData)))
    (fun z => label R M.toHeadData z.1.2 (pos₀ z.1.1 z.1.2) = ↑z.2) := by
  let H := M.toHeadData
  have w : Var {old} (old (V := V)) := rfl
  let c := ((ctx names (objects H)).extend (objects H)).extend (ords H)
  unfold position
  refine T.bind (z := fun z : (Old V × Old V) × O H => z.1.1) c ((w.fst _).fst _)
    (fun z r i b => label R H z.1.2 (cursor R D names P' z.1.2 r i b) = ↑z.2) ?_
  intro Z Δ _ π m r p i u b
  exact Test.ofDef (cursor_name (Γ := Δ) R D names P' (r := r) (i := i) (b := b)
    (x := fun z => (π z).1.2) (a := fun z => (π z).2)
    ((m.var ((Var.snd _ _).fst _)).term H) ((m.var (Var.snd _ _)).term H) (p.term H) (u.term H))
end
end R5WLate
