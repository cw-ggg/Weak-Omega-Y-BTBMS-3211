import R5WRenderRead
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
variable {R} (laws : Laws R D) (sound : Sound R D)
  (strict : StrictMonoOn (lookup R H x) (used R H x))
variable {d : TextOrder R H A} (s : Scale R d K)

variable (names : BareRun.Named H)
include laws sound strict

theorem key_lt (a b : Num V) : nodeKey s x a < nodeKey s x b ↔
    alive R H x b ∧ (alive R H x a → Tests V (indexOf D.compare.program) a b) := by
  by_cases h : alive R H x a
  · by_cases l : alive R H x b
    · rw [node_iff laws sound strict s h.1 l.1, and_iff_right l,imp_iff_right h]
    rw [nodeKey,nodeKey,if_neg l]
    simp [l]
  by_cases l : alive R H x b <;> simp [nodeKey,l,h]

include names in
theorem key_def : BoundedDef.Def V (up {BoundedDef.nat} BoundedDef.nat)
    (fun z => nodeKey s x z.1 < nodeKey s x z.2) := by
  have t : Term H {nat} (nat (V := V)) := .inl rfl
  have h := ((domain R names x).and (lt_test R names (Eval.constant H R.zero)
    (apply_test R names (len_pr Raw.PR.id) (Eval.number H (a := id) t)))).forget
  have b := h.comp (Δ := up {BoundedDef.nat (V := V)} BoundedDef.nat) Prod.snd
    (by rintro _ rfl;exact BoundedDef.Term.snd _ _)
  have u : BoundedDef.Term {BoundedDef.nat} (BoundedDef.nat (V := V)) := .inl rfl
  have cmp := R5WDescent.test_def names (indexOf D.compare.program) (a := Prod.fst) (b := Prod.snd)
    (u.fst BoundedDef.nat) (BoundedDef.Term.snd _ _)
  exact (b.and ((h.fst BoundedDef.nat).imp cmp)).congr fun _ => (key_lt laws sound strict s ..).symm

def code : Render R H (WithBot K) x (originAt R H x) where
  valid := Valid R H x
  key := nodeKey s x
  domain := (domain R names x).forget
  less := key_def laws sound strict s names
  nested a u _ l _ e := ⟨(nested laws u l e).1.supported,(nested laws u l e).2⟩
  read a b u v h := by
    apply node_mono laws sound strict s u v
    have c := (laws (max a b) a b).2.1
    apply ((c a (le_max_left ..)).2 b (le_max_right ..)).mpr
    obtain ⟨i,l,p,r|⟨r,t⟩⟩ := h
    · exact ⟨_,l,p,.inl r⟩
    refine ⟨_,l,p,.inr ⟨r,?_⟩⟩
    obtain ⟨j,f,q,w|⟨w,h⟩⟩ := t
    · exact ⟨_,f,q,.inl w⟩
    refine ⟨_,f,q,.inr ⟨w,?_⟩⟩
    obtain ⟨α,β⟩ := nested laws u r w
    obtain ⟨γ,δ⟩ := nested laws v l f
    have mono := strict_letter R (t := originAt R H x) strict
    rcases Prod.Lex.lt_iff.mp h with h|⟨e,h⟩
    · exact .inl ((mono.lt_iff_lt α.supported γ.supported).mp h)
    exact .inr ⟨mono.injOn α.supported γ.supported e,(node_iff laws sound strict s β δ).mp h⟩
end
end R5WRender
