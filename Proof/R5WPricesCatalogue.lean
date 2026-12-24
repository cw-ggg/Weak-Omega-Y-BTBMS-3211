import R5WPricesStrip
import R5WPricesOld
import R5WFreezePriority

/-! A tail is coded by its least occurrence in the old catalogue. The
search ranges over all tapes and internal offsets, independently of selection. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WPrices
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WChanges Classical
open R5WLogic HeadClock R5WRegister R5WDescent R5WKeys
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A C B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder A] [LinearOrder C] [LinearOrder B] (names : BareRun.Named H)
  {x y : X → Old V} {i j k l : X → Num V} {z : X → O H}

def tapeAt (H : HeadData V) (r : Old V) (i j s : Num V) := text R H r i (add R j s)

include names in
theorem tape_eq (a : Term H Γ (old ∘ x)) (b : Term H Γ (old ∘ y))
    (u : Calc H Γ i) (v : Calc H Γ j) (w : Calc H Γ k) (s : Calc H Γ l) :
    Def H Γ (fun t => tapeAt R H (x t) (i t) (j t) = tapeAt R H (y t) (k t) (l t)) := by
  have r : Calc H (up Γ nat) (Prod.snd : X × Num V → Num V) := Eval.number H (Term.snd H _ _)
  have m := sum_test R names (v.fst nat) r
  have n := sum_test R names (s.fst nat) r
  have g := glyph_test R names (x := x ∘ Prod.fst) (y := y ∘ Prod.fst) (a.fst _) (b.fst _)
    (get_test R names (u.fst nat) m) (get_test R names (w.fst nat) n)
  exact PairTest.all_eq H (g.pad (lt_test R names m (apply_test R names (len_pr Raw.PR.id) (u.fst nat)))
    (lt_test R names n (apply_test R names (len_pr Raw.PR.id) (w.fst nat))))

def Presents (H : HeadData V) (u : Num V → WithBot (Glyph H)) (b : Old V) :=
  ∃ r i j, NameCode.pair H r (OldInduction.old H (R.pair i j)) = b ∧ tapeAt R H r i j = u

omit [LinearOrder A] [LinearOrder C] [LinearOrder B] in
theorem unique_text {u v : Num V → WithBot (Glyph H)} {b : Old V}
    (p : Presents R H u b) (s : Presents R H v b) : u = v := by
  obtain ⟨r,i,j,e,rfl⟩ := p
  obtain ⟨w,k,l,h,rfl⟩ := s
  obtain ⟨rfl,m⟩ := NameCode.pair_inj (e.trans h.symm)
  have q := OldInduction.old_inj H m
  have t := congrArg R.left q
  have d := congrArg R.right q
  rw [R.left_pair,R.left_pair] at t
  rw [R.right_pair,R.right_pair] at d
  rw [t,d]

include names in
theorem presents_def (a : Term H Γ (old ∘ x)) (b : Term H Γ (old ∘ y)) (u : Calc H Γ i) (v : Calc H Γ j) :
    Def H Γ (fun t => Presents R H (tapeAt R H (x t) (i t) (j t)) (y t)) := by
  refine Safe.exOld H ?_
  intro Y Δ π m r g
  refine Safe.exN H ?_
  intro Z Θ ρ n k t
  refine Safe.exN H ?_
  intro W Λ σ h l w
  have f := (m.trans n).trans h
  have c := h.term t
  have d := (n.trans h).term g
  have s := Eval.number H (a := k ∘ σ) c
  have q := Eval.number H (a := l) w
  refine Def.and ?_ (tape_eq R names (x := r ∘ ρ ∘ σ) (y := x ∘ π ∘ ρ ∘ σ) d (f.term a) s q (f.num u) (f.num v))
  refine (pair_test R names s q).useNum (S := fun z => NameCode.pair H (r (ρ (σ z.1)))
    (OldInduction.old H z.2) = y (π (ρ (σ z.1)))) ?_
  exact (Safe.pair_old_def (H := H) (x := r ∘ ρ ∘ σ ∘ Prod.fst) (y := OldInduction.old H ∘ Prod.snd)
    (z := y ∘ π ∘ ρ ∘ σ ∘ Prod.fst) ((f.term b).fst _) (d.fst _) (Term.snd H _ _)).congr
    fun _ => NameCode.pair_eq.symm

variable {d : TextOrder R H A} {q : Pure R H} {p : R5WKeys.Parts H A B}
  (s : Trim d q C) (w : Ranking H) (read : Eval H {old} mark w.code)

def LeastTape (u : Num V → WithBot (Glyph H)) (b : Old V) :=
  Presents R H u b ∧ ∀ y, w.code y < w.code b → ¬ Presents R H u y

include names read in
theorem catalogue (c : C) : ∃ b, LeastTape R w (s.decode c) b := by
  obtain ⟨r,i,j,e⟩ := s.represented c
  let F := fun a => ∃ b, w.code b = a ∧ Presents R H (s.decode c) b
  have p : Def H {mark} F := by
    refine Safe.exOld H ?_
    intro Y Δ π m b t
    have v : Term H {mark} (mark (H := H)) := .inl rfl
    refine Def.and (Def.comp read (fun y => (b y,π y)) ?_) ?_
    · rintro _ (rfl|⟨⟨f,h⟩,rfl⟩)
      · exact m.term v
      obtain rfl : f = old := h
      exact t
    rw [e]
    exact presents_def R names (x := fun _ => r) (y := b) (Term.const H (.old r.property)) t
      (Eval.constant H i) (Eval.constant H j)
  have ex : ∃ a, F a := ⟨_,_,rfl,r,i,j,rfl,e.symm⟩
  obtain ⟨_,⟨b,rfl,g⟩,h⟩ := HullTriangle.least_ord p.forget ex
  exact ⟨b,g,fun y l f => h _ l ⟨y,rfl,f⟩⟩

include names read in
theorem least_def (a : Term H Γ (old ∘ x)) (b : Term H Γ (old ∘ y)) (u : Calc H Γ i) (v : Calc H Γ j) :
    Def H Γ (fun t => LeastTape R w (tapeAt R H (x t) (i t) (j t)) (y t)) := by
  refine (presents_def R names a b u v).and (Safe.allOld H ?_)
  intro Y Δ π m r h
  refine Def.imp ?_ (presents_def R names (x := x ∘ π) (y := r) (m.term a) h (m.num u) (m.num v)).neg
  apply (Safe.compare read).comp (fun z => (r z,y (π z)))
  rintro _ (rfl|⟨⟨f,r⟩,rfl⟩)
  · exact m.term b
  obtain rfl : f = old := r
  exact h

include names read in
theorem letters (c : Complete R d p) : Nonempty (Letters p s.alpha) := by
  choose code good using catalogue R names s w read
  refine ⟨code,fun {a b} h => s.inj (unique_text R (good a).1 (h.symm ▸ (good b).1)),?_⟩
  intro j T Δ r y i a u b
  have e (t) : s.decode (s.alpha.strip j (p.height (r t) (i t))) =
      tapeAt R H (r t) (R5WKeys.rise R (address R H (r t)) (i t)) (span H j) := by
    rw [c.top];exact s.spec j (_, _)
  refine (least_def R names w read a b (rise_test R names a u) (Eval.constant H (span H j))).congr ?_
  intro t
  rw [← e]
  have k := good (s.alpha.strip j (p.height (r t) (i t)))
  constructor
  · intro g
    exact w.inj (le_antisymm (le_of_not_gt fun h => k.2 _ h g.1) (le_of_not_gt fun h => g.2 _ h k.1))
  intro h
  rw [← h]
  exact k
end
end R5WPrices
