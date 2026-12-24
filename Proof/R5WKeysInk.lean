import R5WKeysBuild
import R5WKeysCode
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WKeys
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool R5WFreeze R5WChanges Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder A] [LinearOrder B]
variable (names : BareRun.Named H) {x y : X → Old V} {i j : X → Num V}

include names in
theorem apply_test {F : Raw.Func} (h : Raw.PR F) (l : Calc H Γ i) :
    Calc H Γ (fun z => F R (i z)) := by
  obtain ⟨g,e⟩ := run_graph R names h
  refine (l.fst nat).bind (numbers H) (S := fun z => F R z.2 = z.1.2) ?_
  exact (Def.entry (Term.const H (.old g.property)) (Term.snd H _ _) ((Term.snd H _ _).fst _)).congr
    fun _ => (e _ _).trans eq_comm

include names in
theorem pair_test (l : Calc H Γ i) (r : Calc H Γ j) : Calc H Γ (fun z => R.pair (i z) (j z)) := by
  refine (l.fst nat).bind (numbers H) (S := fun z => R.pair z.2 (j z.1.1) = z.1.2) ?_
  refine ((r.fst nat).fst nat).bind (numbers H) (S := fun z => R.pair z.1.2 z.2 = z.1.1.2) ?_
  exact Safe.pair_def R names (s := fun z : ((X × Num V) × Num V) × Num V => z.1.2) (t := Prod.snd) (j := fun z : ((X × Num V) × Num V) × Num V => z.1.1.2)
    ((Term.snd H _ _).fst _) (Term.snd H _ _) (((Term.snd H _ _).fst _).fst _)

include R names in
theorem num_test (l : Calc H Γ i) (r : Calc H Γ j) : PairTest H Γ i j :=
  ⟨lt_test R names l r,lt_test R names r l⟩

def remembered (H : HeadData V) (x : Old V) (v : Num V) (a : O H) :=
  ∃ p, R.S p = v ∧ R5WFreeze.Slot R H x p a

def ink (H : HeadData V) (x : Old V) (v : Num V) :=
  if h : ∃ a, remembered R H x v a then h.choose else zero H

theorem ink_eq {r : Old V} {v : Num V} {a : O H} (p : remembered R H r v a) : ink R H r v = a := by
  have h : ∃ b, remembered R H r v b := ⟨a,p⟩
  rw [ink,dif_pos h]
  obtain ⟨i,l,t⟩ := h.choose_spec
  obtain ⟨j,r,u⟩ := p
  obtain rfl := R.succ_injective (l.trans r.symm)
  exact R5WFreeze.single R t u

include names in
theorem remembered_test {a : X → O H} (t : Term H Γ (old ∘ x)) (l : Calc H Γ i)
    (p : Term H Γ (mark ∘ a)) : Def H Γ (fun z => remembered R H (x z) (i z) (a z)) := by
  refine Safe.exN H ?_
  intro Y Δ π h y q
  have c := apply_test R names Raw.PR.id.succ (Eval.number H (a := y) q)
  exact (Eval.num_eq c (l.comp π h)).and (Safe.slot_def R names (x := x ∘ π) (i := y) (a := a ∘ π)
    (h.term t) q (h.term p))

include names in
theorem ink_test (t : Term H Γ (old ∘ x)) (l : Calc H Γ i) :
    Eval H Γ mark (fun z => ink R H (x z) (i z)) := by
  have c := remembered_test R names (x := x ∘ Prod.fst) (a := Prod.snd) (t.fst mark) (l.fst mark) (Term.snd H _ _)
  have e := Safe.eq_mark (x := fun _ => zero H) (y := Prod.snd)
    (Term.const H (.old (obj H (zero H)).property)) (Term.snd H Γ mark)
  refine (c.or (((c.ex (Safe.marks H)).neg.fst mark).and e)).congr ?_
  rintro ⟨u,b⟩
  change _ ↔ ink R H (x u) (i u) = b
  by_cases h : ∃ a, remembered R H (x u) (i u) a
  · constructor
    · exact fun v => ink_eq R (v.resolve_right fun q => q.1 h)
    intro v;rw [ink,dif_pos h] at v;exact .inl (v ▸ h.choose_spec)
  rw [ink,dif_neg h]
  exact ⟨fun v => (v.resolve_left fun p => h ⟨_,p⟩).2,fun v => .inr ⟨h,v⟩⟩
end
end R5WKeys
