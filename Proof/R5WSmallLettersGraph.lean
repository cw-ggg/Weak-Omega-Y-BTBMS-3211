import R5WGoodPartFinite

/-! 从附高先序词的冻结名界构造旧码界。按词内位置只收集实际读到的名。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WSmallLetters
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WChanges Classical
open HeadClock R5WRegister R5WDescent R5WPrices R5WChoose R5WArrivals R5WKeys
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HullTriangle (mark)
noncomputable section
variable {U X A B C : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {n : ℕ} [LinearOrder A] [LinearOrder B] [LinearOrder C]
  {r : X → Old V} {w i : X → Num V} (names : BareRun.Named H)

abbrev paint (H : HeadData V) (x : Old V) (v j : Num V) := ink R H x (R.right (get R v j))

def Below (H : HeadData V) (x : Old V) (v : Num V) (a : O H) :=
  ∀ j < len R v, paint R H x v j ≤ a

include names in
theorem paint_eval (t : Term H Γ (old ∘ r)) (u : Calc H Γ w) (v : Calc H Γ i) :
    Eval H Γ mark (fun z => paint R H (r z) (w z) (i z)) :=
  ink_test R names t (apply_test R names Raw.PR.id.right (get_test R names u v))

def Line (H : HeadData V) (x : Old V) (v : Num V) (g : Old V) :=
  ∀ j < len R v, ∀ y, At H g j y ↔ obj H (paint R H x v j) = y

include names in
theorem line_def {g : X → Old V} (t : Term H Γ (old ∘ r)) (u : Calc H Γ w)
    (p : Term H Γ (old ∘ g)) : Def H Γ (fun z => Line R H (r z) (w z) (g z)) := by
  have j : Calc H (up Γ nat) (Prod.snd : X × Num V → _) := Eval.number H (Term.snd H _ _)
  have e := paint_eval R names (r := r ∘ Prod.fst) (t.fst _) (u.fst _) j
  have a := Safe.entry_old_def (z := g ∘ Prod.fst ∘ Prod.fst)
    (x := fun z : (X × Num V) × Old V => OldInduction.old H z.1.2) (y := Prod.snd)
    ((p.fst nat).fst old) ((Term.snd H Γ nat).fst _) (Term.snd H _ _)
  have b := (e.fst old).bind (Safe.marks H) (S := fun z => obj H z.2 = z.1.2)
    (Safe.eq_old_def (x := obj H ∘ Prod.snd) (y := fun z : ((X × Num V) × Old V) × O H => z.1.2)
      (Term.snd H _ _) ((Term.snd H _ _).fst _))
  exact ((lt_test R names j (apply_test R names (len_pr Raw.PR.id) (u.fst _))).imp
    ((a.iff b).all (olds H))).all (numbers H)

include names in
theorem line_exists (x : Old V) (v : Num V) : ∃ g,
    Graph.OnDomain (part V) g (OldInduction.old H (len R v)) ∧ Line R H x v g := by
  let P := fun y z => ∃ j, OldInduction.old H j = y ∧ obj H (paint R H x v j) = z
  have q : Binary (W := part V) P := by
    refine binary (H := H) (Safe.exN H ?_)
    intro Y Δ π m j t
    have o : Term H {old} (old (V := V)) := .inl rfl
    refine (Safe.eq_old_def (x := OldInduction.old H ∘ j) (y := Prod.fst ∘ π) t (m.term (o.fst _))).and ?_
    have e := paint_eval R names (r := fun _ => x) (Term.const H (.old x.property))
      (Eval.constant H v) (Eval.number H (a := j) t)
    exact e.bind (Safe.marks H) (S := fun z => obj H z.2 = (π z.1).2)
      (Safe.eq_old_def (x := obj H ∘ Prod.snd) (y := Prod.snd ∘ π ∘ Prod.fst)
        (Term.snd H _ _) ((m.term (Term.snd H _ _)).fst _))
  obtain ⟨g,d,e⟩ := graph H.model (OldInduction.old H (len R v)) q (by
    intro y my
    obtain ⟨j,rfl,_⟩ := NameCode.pos_mem H _ my
    refine ⟨obj H (paint R H x v j),fun z => ⟨?_,?_⟩⟩
    · rintro ⟨k,f,rfl⟩
      rw [OldInduction.old_inj H f]
    rintro rfl; exact ⟨j,rfl,rfl⟩)
  refine ⟨g,d,fun j l y => (e _ _).trans ?_⟩
  constructor
  · rintro ⟨_,k,f,rfl⟩; rw [OldInduction.old_inj H f]
  intro h
  exact ⟨(num_order names _ _ R.less).mpr l,j,rfl,h⟩

variable {R} {d : TextOrder R H A} {P : Parts H A B} {F : Alphabet A C}
  (b : Letters P F) (top : Complete R d P)

def Output (j : Nat) (g : Old V) (v t : Num V) (y : Old V) :=
  ∃ x i, rise R (address R H x) i = v ∧ baseAt R H x = t ∧ Line R H x v g ∧
    b.code (F.strip j (P.height x i)) = y

include top in
theorem unique {j : Nat} {g y z : Old V} {v t : Num V}
    (p : Output (R := R) b j g v t y) (q : Output (R := R) b j g v t z) : y = z := by
  obtain ⟨x,i,u,a,m,rfl⟩ := p
  obtain ⟨x',i',u',a',m',rfl⟩ := q
  rw [top.top,height,height,u,u']
  refine congrArg (fun h => b.code (F.strip j h)) ((d.same ..).mpr ?_)
  funext k
  rw [text,text]
  split
  · rename_i l
    have eq := obj_inj H ((m _ l _).mp ((m' _ l _).mpr rfl))
    unfold baseAt at a a'
    simp only [glyph,a,a',paint] at eq ⊢
    rw [eq]
  rfl

include names in
theorem output_def {g y : X → Old V} (j : Nat) (p : Term H Γ (old ∘ g))
    (u : Calc H Γ w) (v : Calc H Γ i) (a : Term H Γ (old ∘ y)) :
    Def H Γ (fun z => Output (R := R) b j (g z) (w z) (i z) (y z)) := by
  refine Safe.exOld H ?_
  intro Y Δ π m x tx
  refine Safe.exN H ?_
  intro Z Θ ρ s k tk
  have c := s.term tx
  have t := Eval.number H (a := k) tk
  have l := m.trans s
  have e := (Safe.column_read R names phys_pr).comp (Θ := Θ) (x ∘ ρ) (by rintro _ rfl;exact c)
  exact (Eval.num_eq (rise_test R names (x := x ∘ ρ) c t) (l.num u)).and
    ((Eval.num_eq e (l.num v)).and ((line_def R names (r := x ∘ ρ) (g := g ∘ π ∘ ρ)
      c (l.num u) (l.term p)).and (b.read j (r := x ∘ ρ) (y := y ∘ π ∘ ρ) c t (l.term a))))

end
end R5WSmallLetters
