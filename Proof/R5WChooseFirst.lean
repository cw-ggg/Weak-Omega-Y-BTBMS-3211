import R5WChooseBest

/-! The least bad name and its readable graph are computed from the preselection table. -/
set_option autoImplicit false
namespace R5WChoose
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder E] {C : Events V E} [LinearOrder K]
  {T : E → Fibre H K S} {β : E → Label H} {A : Raw (Tests V)}

noncomputable def tag : Label H → O H
  | ⊥ => zero H
  | (a : O H) => next H a

theorem strict_tag (H : HeadData V) : StrictMono (tag (H := H)) := by
  intro a b l
  cases b with
  | none => exact (not_lt_of_ge bot_le l).elim
  | some b =>
    cases a with
    | none => exact (HeadClock.zero_le H b).trans_lt (lt_next H b)
    | some a => exact (HeadClock.next_le H (WithBot.coe_lt_coe.mp l)).trans_lt (lt_next H b)

structure TableData (C : Events V E) (T : E → Fibre H K S) : Prop where
  member : Def V (up {C.code} old) (fun z => (T z.1).member z.2)
  label : Eval V (up {C.code} old) mark (fun z => tag ((T z.1).name z.2))
  less : Def V (up (up {C.code} old) old)
    (fun z => (T z.1.1).key z.1.2 < (T z.1.1).key z.2)

namespace TableData
variable (w : TableData C T)
include w

theorem atName {e : X → E} {x : X → Old V} (u : Term Γ (C.code ∘ e)) (v : Term Γ (old ∘ x))
    {a : X → Label H} (q : Eval V Γ mark (fun z => tag (a z))) :
    Def V Γ (fun z => (T (e z)).member (x z) ∧ (T (e z)).name (x z) = a z) := by
  have f : ∀ t ∈ up {C.code} old, Term Γ (t ∘ fun z => (e z,x z)) := by
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact v
    obtain rfl : j = C.code := hj
    exact u
  exact (w.member.comp _ f).and ((q.bind (bounded H) (w.label.comp _ f)).congr
    fun _ => (strict_tag H).injective.eq_iff)

theorem pool (a : Label H) : Pool C T a := by
  have u : Term {C.code} C.code := .inl rfl
  exact ⟨w.atName (e := Prod.fst) (x := Prod.snd) (a := fun _ => a) (u.fst old)
    (Term.snd _ _) (Eval.of_term mark_inj (Term.const _)),w.less⟩

theorem badCodes (h : letI := numOrder H; KeyDecode.Numbers A) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
      Def V (up {C.code} mark) (fun z => ∃ a v, (T z.1).candidate D a v ∧ tag a = z.2) := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  have u : Term {C.code} C.code := .inl rfl
  let b := fun z : E × Old V => (T z.1).name z.2
  have m := w.atName (e := fun z : (E × Old V) × Old V => z.1.1) (x := Prod.snd)
    (a := b ∘ Prod.fst) ((u.fst old).fst old) (Term.snd _ _) (w.label.fst old)
  have bad := Sheet.badAt h (e := Prod.fst) (x := Prod.snd) (a := b)
    (u.fst old) (Term.snd _ _) m w.less D adm
  have d : Def V (up (up {C.code} mark) old) (fun z =>
      (T z.1.1).bad D (b (z.1.1,z.2)) z.2 ∧ tag (b (z.1.1,z.2)) = z.1.2) := by
    apply ((bad.fst mark).and w.label).comp (fun z : (E × O H) × Old V => ((z.1.1,z.2),z.1.2))
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩)
    · exact (Term.snd _ _).fst _
    · exact Term.snd _ _
    obtain rfl : j = C.code := hj
    exact (u.fst _).fst _
  apply (d.ex (olds H)).congr
  rintro ⟨e,r⟩
  constructor
  · rintro ⟨x,⟨v,c,_⟩,k⟩
    exact ⟨_,v,c,k⟩
  rintro ⟨a,v,c,k⟩
  refine ⟨v ⊥,?_⟩
  change (T e).bad D ((T e).name (v ⊥)) (v ⊥) ∧ tag ((T e).name (v ⊥)) = r
  rw [(c.2.1 ⊥).2]
  exact ⟨⟨v,c,rfl⟩,k⟩

/-- The empty event receives the bottom name. `bit` distinguishes this
from the genuinely bad bottom fibre. -/
theorem first (h : letI := numOrder H; KeyDecode.Numbers A) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
      ∃ β, Nonempty (FirstNames H C β) ∧ Sheet C T β ∧
        Def V {C.code} (fun e => ∃ a v, (T e).candidate D a v) ∧
        ∀ e, (∃ a v, (T e).candidate D a v) → (T e).leastBad D (β e) := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  let P := fun e (r : O H) => ∃ a v, (T e).candidate D a v ∧ tag a = r
  have small := w.badCodes h D adm
  have bit : Def V {C.code} (fun e => ∃ a v, (T e).candidate D a v) :=
    (small.ex (bounded H)).congr fun _ => ⟨fun ⟨_,a,v,b,_⟩ => ⟨a,v,b⟩,
      fun ⟨a,v,b⟩ => ⟨_,a,v,b,rfl⟩⟩
  let Q := fun e (r : O H) => (P e r ∧ ∀ s, s < r → ¬P e s) ∨
    (¬(∃ a v, (T e).candidate D a v) ∧ tag (⊥ : Label H) = r)
  have t : Term {C.code} C.code := .inl rfl
  have q : Def V (up {C.code} mark) (fun z => Q z.1 z.2) := by
    refine (small.and ?_).or ((bit.neg.fst mark).and (eq_mark (x := fun _ => tag (⊥ : Label H))
      (y := Prod.snd) (Term.const _) (Term.snd _ _)))
    refine allOrd ?_
    intro Y Δ π m a v
    refine (lt_mark (x := a) (y := fun z => (π z).2) v (m.term (Term.snd _ _))).imp (Def.neg ?_)
    apply small.comp (fun z => ((π z).1,a z))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact v
    obtain rfl : j = C.code := hj
    exact m.term (t.fst mark)
  have pick (e) : ∃ a, (∀ r, Q e r ↔ tag a = r) ∧
      ((∃ a v, (T e).candidate D a v) → (T e).leastBad D a) := by
    by_cases b : ∃ a v, (T e).candidate D a v
    · have test : Def V {mark} (P e) := by
        apply small.comp (fun r => (e,r))
        rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
        · exact .inl rfl
        obtain rfl : j = C.code := hj
        exact Term.const (C.code e)
      obtain ⟨a,v,c⟩ := b
      obtain ⟨_,⟨u,d,k,rfl⟩,mn⟩ := least_ord test ⟨_,a,v,c,rfl⟩
      have l : P e (tag u) := ⟨u,d,k,rfl⟩
      refine ⟨u,fun r => ?_,fun _ => ⟨⟨_,d,k,rfl⟩,?_⟩⟩
      · constructor
        · rintro (⟨p,m⟩|⟨n,_⟩)
          · exact le_antisymm (le_of_not_gt fun j => mn _ j p) (le_of_not_gt fun j => m _ j l)
          exact (n ⟨_,d,k⟩).elim
        rintro rfl
        exact .inl ⟨l,mn⟩
      rintro a x ⟨y,cy,_⟩
      exact le_of_not_gt fun lt => mn _ (strict_tag H lt) ⟨_,y,cy,rfl⟩
    refine ⟨⊥,fun r => ?_,fun t => (b t).elim⟩
    exact ⟨fun z => z.elim (fun ⟨⟨_,_,k,_⟩,_⟩ => (b ⟨_,_,k⟩).elim) And.right,
      fun e => .inr ⟨b,e⟩⟩
  choose β code least using pick
  have f : Eval V {C.code} mark (tag ∘ β) := q.congr fun z => code _ _
  exact ⟨β,⟨tag ∘ β,f,fun _ _ => (strict_tag H).lt_iff_lt⟩,
    ⟨w.atName (e := Prod.fst) (x := Prod.snd) (a := β ∘ Prod.fst) (t.fst old)
      (Term.snd _ _) (f.fst old),w.less⟩,bit,least⟩
end TableData
#print axioms strict_tag
#print axioms TableData.badCodes
#print axioms TableData.first
end R5WChoose
