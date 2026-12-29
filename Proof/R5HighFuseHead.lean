import R4ReverseRecursion
import OneYTruth.Gap.EarlyHead

/-! 用旧部自身的可构造史取反射域。闭点取自内部有限迭代。 -/
set_option autoImplicit false
namespace R5HighFuse
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second Function
open BoundedDef HullClosure HullTriangle HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)}

structure Base (H : HeadData V) : Prop where
  names : BareRun.Named H
  hc : Graph.HC (part V)
  vl : Constructible Truth.checks (part V)
  no : ¬∃ f, Graph.Surj V f H.omega H.height

namespace Base
variable (B : Base H)

abbrev idx (q : Cut H) : O H := ⟨q.val,q.property.2⟩
noncomputable abbrev level (q : Cut H) := Early H B.vl (idx q)

theorem inside {q : X → Cut H} {x : X → Old V}
    (m : Term Γ (fun z => (x z).val)) (l : Term Γ (fun z => label (q z))) :
    Def V Γ (fun z => Mem (part V) (x z) (B.level (q z))) := by
  have d : Def V Γ (fun z => ∃ a, B.level (q z) = a ∧ Mem (part V) (x z) a) := by
    refine exOld H ?_
    intro Y Δ π w a t
    exact (early_def H B.vl (i := idx ∘ q ∘ π) (w.term l) t).and (mem_old_def (w.term m) t)
  exact d.congr fun _ => by simp

theorem trans (q : Cut H) : Head.Trans (part V) (B.level q) := by
  obtain ⟨_,_,c,g,b,r,row⟩ := early_spec H B.vl (idx q)
  obtain ⟨L,D⟩ := PacketTower.family H (HullCatalog.transfer H r)
  have e := ((HullCatalog.window H).record _ _ _ _ _).mp row
  have d := D.trans H _ (D.run.2.2.2.1 _ _ _ _ e).1
  rw [← D.unique e] at d
  exact fun x p y m => d x.val p y.val m

theorem nested {i j : O H} (lt : i < j) {x : Old V} (m : Mem (part V) x (Early H B.vl i)) :
    Mem (part V) x (Early H B.vl j) := by
  obtain ⟨_,_,c,g,b,r,row⟩ := early_spec H B.vl j
  obtain ⟨a,d,t,y⟩ := r.2.2.1 (obj H i) (.inl ((r.2.2.2.1 _ _ _ _ row).1.down r.1 lt))
  rw [early_eq H B.vl (i := i) (a := a) (d := d) (t := t) ⟨c,g,b,r,y⟩] at m
  obtain ⟨L,D⟩ := PacketTower.family H (HullCatalog.transfer H r)
  have e := ((HullCatalog.window H).record _ _ _ _ _).mp row
  have f := ((HullCatalog.window H).record _ _ _ _ _).mp y
  have v := D.nested H (mark i) (mark j) lt (D.run.2.2.2.1 _ _ _ _ e).1 x.val
  rw [show mark i = (HullCatalog.window H).e (obj H i) from rfl,show mark j = (HullCatalog.window H).e (obj H j) from rfl,
    ← D.unique f,← D.unique e] at v
  exact v m

theorem mono {i j : Cut H} (l : i ≤ j) {x : Old V} (m : Mem (part V) x (B.level i)) :
    Mem (part V) x (B.level j) := by
  rcases l.lt_or_eq with lt|rfl
  · exact B.nested (i := idx i) (j := idx j) lt m
  exact m

theorem above (x : Old V) : ∃ s, Mem (part V) x (B.level s) := by
  obtain ⟨c,g,b,h,m⟩ := B.vl x
  rw [Truth.local_exact] at h
  obtain ⟨v,s,p⟩ := h.2.2.2.2
  let i := asOrd H c h.1
  obtain ⟨y,l,e⟩ := (chart H).lim _ (max_lt (gamma_lt H) i.property)
  obtain ⟨a,t⟩ := max_lt_iff.mp e
  refine ⟨⟨y,a,l⟩,B.nested (i := i) t ?_⟩
  rw [early_eq H B.vl (i := i) (a := b) (d := v) (t := s) ⟨c,g,b,h,p⟩]
  exact m

include B in
theorem collect (P : Num V → Old V → Prop)
    (p : Def V (up {nat} old) (fun z => P z.1 z.2)) (ok : ∀ n, ∃ y, P n y) :
    ∃ b : Old V, ∀ n, ∃ y, Mem (part V) y b ∧ P n y := by
  obtain ⟨A,h,law,mix,_⟩ := B.names.arithmetic
  letI := numOrder H
  obtain ⟨proj⟩ := EdgeCode.projections B.names.frame A h.zero h.succ law mix
  obtain ⟨ls⟩ := HullCatalog.listings H B.hc B.vl
  let C : Resources H A := ⟨ls,proj,B.no⟩
  let Q := fun (n : Num V) (q : Cut H) => ∃ y, Mem (part V) y (B.level q) ∧ P n y
  have small : Def V (up {nat} label) (fun z => Q z.1 z.2) := by
    refine exOld H ?_
    intro Y Δ π w y t
    refine (B.inside (q := Prod.snd ∘ π) t (w.term (Term.snd _ _))).and ?_
    apply p.comp (fun z => ((π z).1,y z))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact t
    obtain rfl : j = nat := hj
    exact w.term ((show Term {nat} (nat (V:=V)) from .inl rfl).fst label)
  have total (n) : ∃ q, Q n q := by
    obtain ⟨x,px⟩ := ok n
    obtain ⟨q,m⟩ := B.above x
    exact ⟨q,x,m,px⟩
  obtain ⟨q,e⟩ := C.bound Q small total (by
    rintro _ _ _ l ⟨x,m,t⟩
    exact ⟨_,B.mono l m,t⟩)
  exact ⟨_,e⟩

include B in
theorem close_cut
    (s : Cut H) (P : Cut H → Cut H → Prop)
    (p : Def V (up {label} label) (fun z => P z.1 z.2))
    (ok : ∀ x, ∃ y, P x y) (inc : ∀ x y, P x y → x < y) :
    ∃ δ, s < δ ∧ ∀ x, x < δ → ∃ u v, x < u ∧ u < v ∧ v < δ ∧ P u v := by
  letI := numOrder H
  obtain ⟨A,h,law,mix,_⟩ := B.names.arithmetic
  obtain ⟨proj⟩ := EdgeCode.projections B.names.frame A h.zero h.succ law mix
  obtain ⟨ls⟩ := HullCatalog.listings H B.hc B.vl
  obtain ⟨f,d,good⟩ := select_cut P p ok
  obtain ⟨b,w,z,step⟩ := iterate B.names.frame h s f d
  obtain ⟨a,bd⟩ := boundOfListed ls proj A B.no w
  have bound : Def V {label} (fun y : Cut H => ∀ n, b n ≤ y) := by
    let E := label (H := H)
    let L : Term {E} E := .inl rfl
    let N := nat (V := V)
    let B := up {E} N
    have l : Def V (up B E) (fun x => b x.1.2 = x.2) := by
      apply Def.comp w (fun x : (Cut H × Num V) × Cut H => (x.1.2,x.2))
      rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
      · exact Term.snd _ _
      obtain rfl : j = nat := hj
      exact (Term.snd _ _).fst E
    obtain ⟨_,c⟩ := cuts H
    have q := ((l.and (cut_le (f := Prod.snd) (g := fun z => z.1.1)
      (Term.snd _ _) ((L.fst N).fst E))).ex c).all (BoundedDef.numbers H)
    exact q.congr fun _ => by simp
  obtain ⟨δ,upper,mn⟩ := least_cut bound ⟨a,bd⟩
  have edge (n) : P (b n) (b (A.S n)) := by rw [step]; exact good _
  have strict (n) : b n < δ := (inc _ _ (edge n)).trans_le (upper _)
  refine ⟨δ,z ▸ strict A.zero,fun x lt => ?_⟩
  obtain ⟨n,l⟩ : ∃ n, x < b n := by
    by_contra none
    exact lt.not_ge (mn x fun n => le_of_not_gt fun t => none ⟨n,t⟩)
  exact ⟨_,_,l,inc _ _ (edge n),strict _,edge n⟩

end Base
end R5HighFuse
