import R5WLimitsWide

/-! An internally finite list of source records can cover the moving labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5WLimits
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest Fusion R5WDescent R5WChoose R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OneY.PairPTO.ACA.Second.Formula
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {n : ℕ} {M : Thin.Model true (n+1) V}
  {P : Setup C M.toHeadData n K S} {g : U} {A : Raw (Tests V)}

def Seen (P : Setup C H n K S) (u : E) (d : Num V → Old V) (i : Num V) (y : Old V) :=
  letI := numOrder H
  ∃ j, j < i ∧ (P.raw u).name y = (P.raw u).name (d j)

def Segment (P : Setup C H n K S) (g : U) (u : E) (d : Num V → Old V) (i : Num V) :=
  ∃ s : Old V, ∀ y, Mem (part V) y s ↔ P.picked (view V g) u y ∧ Seen P u d i y

theorem segment_def (P : Setup C H n K S) (g : U) (u : E) {d : Num V → Old V}
    (w : Eval V {nat} old d) : Def V {nat} (Segment P g u d) := by
  letI := numOrder H
  have t : Term {nat} (nat (V := V)) := .inl rfl
  refine exOld H ?_
  intro X Γ n m s p
  refine allOld H ?_
  intro Y Δ π k y q
  refine (Def.mem q (k.term p)).iff
    ((P.picked_def (known_view (Term.const g)) (e := fun _ => u) (x := y) (Term.const _) q).and ?_)
  unfold Seen
  refine Def.ex (S := fun z : Y × Num V => z.2 < n (π z.1) ∧ (P.raw u).name (y z.1) = (P.raw u).name (d z.2)) ?_ (numbers H)
  let Θ := up Δ (nat (V := V))
  let ρ : Y × Num V → Y := Prod.fst
  let j : Y × Num V → Num V := Prod.snd
  have r : Map Θ Δ ρ := Map.fst _ _
  have a : Term Θ (nat ∘ j) := Term.snd _ _
  refine (Def.mem a ((m.trans (k.trans r)).term t)).and ?_
  have read : Eval V Θ old (d ∘ j) := w.comp j (by rintro _ rfl; exact a)
  refine read.bind (olds H) (S := fun z => (P.raw u).name (y (ρ z.1)) = (P.raw u).name z.2) ?_
  have f := P.test (Γ := up Θ (old (V := V))) (W := fun _ => view V g)
    (known_view (Term.const g)) (e := fun _ => u) (Term.const _)
  have l := f.name (x := y ∘ ρ ∘ Prod.fst) ((r.term q).fst old)
  have b := f.name (x := Prod.snd) (Term.snd _ _)
  exact (b.bind (bounded H) l).congr fun _ => (strict_tag H).injective.eq_iff

theorem segment (P : Setup C H n K S) (g : U) (u : E) (prev : FixedRows P g u)
    {d : Num V → Old V} (w : Eval V {nat} old d) : ∀ i, Segment P g u d i := by
  letI := numOrder H
  apply P.names.frame.induction _ ((segment_def P g u w).reals H)
  intro i ih
  rcases P.h.pred i with rfl|⟨j,rfl⟩
  · refine ⟨obj H (zero H),fun y => iff_of_false (HeadClock.empty H y) ?_⟩
    rintro ⟨_,k,l,_⟩
    exact P.h.zero k ((P.h.agree _ _).mpr l)
  obtain ⟨s,h⟩ := ih j ((P.h.agree _ _).mpr (P.h.step j))
  obtain ⟨v,r⟩ := FixedRows.get P g _ prev ((P.raw u).name (d j))
  obtain ⟨z,p⟩ := Image.double H.model s v
  obtain ⟨t,q⟩ := PairLex.unionSet H.model z
  refine ⟨t,fun y => ?_⟩
  rw [q]
  constructor
  · rintro ⟨a,ma,b⟩
    rcases (p _).mp ma with rfl|rfl
    · obtain ⟨k,i,l,f⟩ := (h _).mp b
      exact ⟨k,i,(P.h.lt_succ _ _).mpr l.le,f⟩
    obtain ⟨k,f⟩ := (r _).mp b
    exact ⟨k,j,P.h.step _,f⟩
  rintro ⟨k,i,l,f⟩
  rcases ((P.h.lt_succ _ _).mp l).eq_or_lt with rfl|m
  · exact ⟨v,(p _).mpr (.inr rfl),(r y).mpr ⟨k,f⟩⟩
  exact ⟨s,(p _).mpr (.inl rfl),(h y).mpr ⟨k,i,m,f⟩⟩
end R5WLimits
