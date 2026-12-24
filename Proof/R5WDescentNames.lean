import R4ReverseRecursion

/-! A single registered occurrence for an entire internal request. -/
set_option autoImplicit false
namespace R5WDescent
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullClosure HullTriangle HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {i : ℕ} {ex : Bool}

/-- The graph object is itself the unrestricted request. -/
def Represents (H : HeadData V) (g : Old V) (d : Num V → Old V) : Prop :=
  Graph.OnDomain (part V) g (NatPlus.wObj H) ∧
  ∀ n y, Graph.Entry (part V) g (OldInduction.old H n) y ↔ d n = y

def Admissible (H : HeadData V) (d : Num V → Old V) : Prop := ∃ g, Represents H g d

theorem Represents.eval {g : Old V} {d : Num V → Old V} (w : Represents H g d)
    {n : X → Num V} (t : Term Γ (fun x => (n x).val)) : Eval V Γ old (d ∘ n) :=
  (Def.entry (Term.const g.val) (t.fst old) (Term.snd _ _)).congr fun z =>
    (Image.entry_part H g (OldInduction.old H (n z.1)) z.2).symm.trans (w.2 _ _)

/-- Missing slots are allowed, with no external bound on the lengths of the histories. -/
structure Slots (H : HeadData V) where
  atSlot : Old V → Num V → O H → Prop
  single : ∀ r j a b, atSlot r j a → atSlot r j b → a = b
  small : Def V (up (up {old} nat) mark) (fun z => atSlot z.1.1 z.1.2 z.2)

theorem Slots.read (s : Slots H) {r : X → Old V} {n : X → Num V} {a : X → O H}
    (u : Term Γ (fun x => (r x).val)) (v : Term Γ (fun x => (n x).val))
    (w : Term Γ (fun x => mark (a x))) : Def V Γ (fun x => s.atSlot (r x) (n x) (a x)) := by
  apply s.small.comp (fun x => ((r x,n x),a x))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩)
  · exact w
  · exact v
  obtain rfl : j = old := hj
  exact u

/-- A partial functional table on two numerical indices can be bounded without
assuming any old object containing the whole table. -/
theorem boundSlots (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
    (s : Slots M.toHeadData) {d : Num V → Old V} (adm : Admissible M.toHeadData d) :
    ∃ z : O M.toHeadData, ∀ n j a, s.atSlot (d n) j a → a < z := by
  let H := M.toHeadData
  letI := numOrder H
  obtain ⟨g,rep⟩ := adm
  obtain ⟨A,h,law,mix,_⟩ := names.arithmetic
  obtain ⟨proj⟩ := EdgeCode.projections names.frame A h.zero h.succ law mix
  obtain ⟨ls⟩ := HullCatalog.listings H M.hc M.vl
  let C : Resources H A := ⟨ls,proj,M.no⟩
  have projL : Calc H {nat} A.left :=
    (Def.entry (Term.const proj.l) ((show Term {nat} (nat (V := V)) from .inl rfl).fst nat)
      (Term.snd _ _)).congr fun _ => (proj.left _ _).trans ((A.fst_graph _ _).trans eq_comm)
  have projR : Calc H {nat} A.right :=
    (Def.entry (Term.const proj.r) ((show Term {nat} (nat (V := V)) from .inl rfl).fst nat)
      (Term.snd _ _)).congr fun _ => (proj.right _ _).trans ((A.snd_graph _ _).trans eq_comm)
  let get := fun (k : Num V) (a : O H) => s.atSlot (d (A.left k)) (A.right k) a
  have small : Def V (up {nat} mark) (fun z => get z.1 z.2) := by
    refine Eval.useNum (H := H) (projL.fst mark) (S := fun z =>
      s.atSlot (d z.2) (A.right z.1.1) z.1.2) ?_
    refine Eval.useNum (H := H) ((projR.fst mark).fst nat) (S := fun z =>
      s.atSlot (d z.1.2) z.2 z.1.1.2) ?_
    let Γ := up {nat (V := V)} (mark (H := H))
    refine Eval.bind (rep.eval (n := fun z : ((Num V × O H) × Num V) × Num V => z.1.2) ((Term.snd Γ nat).fst nat)) (olds H)
      (S := fun z => s.atSlot z.2 z.1.2 z.1.1.1.2) ?_
    exact s.read (Term.snd _ _) ((Term.snd _ _).fst old)
      ((((Term.snd {nat} mark).fst nat).fst nat).fst old)
  let Q := fun (k : Num V) (z : Cut H) => ∀ a : O H, get k a → a.val < z.val
  have defn : Def V (up {nat} label) (fun z => Q z.1 z.2) := by
    let Γ := up {nat (V := V)} (label (H := H))
    have t : Def V (up Γ mark) (fun z => get z.1.1 z.2) := by
      apply small.comp (fun z : (Num V × Cut H) × O H => (z.1.1,z.2))
      rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
      · exact Term.snd _ _
      obtain rfl : j = nat := hj
      exact ((show Term {nat} (nat (V := V)) from .inl rfl).fst label).fst mark
    exact (t.imp (Def.mem (Term.snd Γ mark) ((Term.snd _ _).fst mark))).all (bounded H)
  have total (k : Num V) : ∃ z, Q k z := by
    by_cases e : ∃ a, get k a
    · obtain ⟨a,ha⟩ := e
      obtain ⟨x,xlo,hx⟩ := (chart H).lim _ (max_lt (gamma_lt H) a.property)
      obtain ⟨lo,lt⟩ := max_lt_iff.mp hx
      exact ⟨⟨x,lo,xlo⟩,fun b hb => (s.single _ _ _ _ ha hb) ▸ lt⟩
    obtain ⟨x,xlo,hx⟩ := (chart H).lim _ (gamma_lt H)
    exact ⟨⟨x,hx,xlo⟩,fun a ha => (e ⟨a,ha⟩).elim⟩
  obtain ⟨z,hz⟩ := C.bound Q defn total (fun _ _ _ le q a ha => lt_of_lt_of_le (q a ha) le)
  refine ⟨⟨z.val,z.property.2⟩, fun n j a ha => hz (A.pair n j) a ?_⟩
  simpa only [get,A.left_pair,A.right_pair] using ha

/-- This relation fixes the bottom table before the terminal sequence is known.
A code may be absent, but no name can issue two different requests. -/
def Issued (H : HeadData V) (a : O H) (g : Old V) : Prop :=
  ∃ c z, HullCatalog.Value H c g ∧ combine c z = a

theorem issued_def {a : X → O H} {g : X → Old V}
    (u : Term Γ (fun x => mark (a x))) (v : Term Γ (fun x => (g x).val)) :
    Def V Γ (fun x => Issued H (a x) (g x)) := by
  refine exOrd ?_
  intro Y Δ π m c l
  refine exOrd ?_
  intro Z Θ ρ w z t
  exact (HullCatalog.value_def (w.term l) ((m.trans w).term v)).and
    (combine_def (w.term l) t ((m.trans w).term u))

theorem issued_unique {a : O H} {g t : Old V} (p : Issued H a g) (q : Issued H a t) : g = t := by
  obtain ⟨c,z,x,rfl⟩ := p
  obtain ⟨b,w,y,e⟩ := q
  obtain rfl := (combine_inj e).1
  exact HullCatalog.value_unique x y

theorem issueAbove (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
    (s : Slots M.toHeadData) {d : Num V → Old V} {g : Old V}
    (rep : Represents M.toHeadData g d) (b : O M.toHeadData) :
    ∃ a, Issued M.toHeadData a g ∧ b < a ∧
      ∀ n j t, s.atSlot (d n) j t → t < a := by
  obtain ⟨z,hz⟩ := boundSlots M names s ⟨g,rep⟩
  obtain ⟨c,hc⟩ := HullCatalog.all_covered _ M.vl g
  have step := (combine_lo c (max b z)).2
  exact ⟨_,⟨_,_,hc,rfl⟩,(le_max_left _ _).trans_lt step,
    fun n j t l => (hz n j t l).trans ((le_max_right _ _).trans_lt step)⟩

#print axioms Represents.eval
#print axioms Slots.read
#print axioms boundSlots
#print axioms issued_def
#print axioms issued_unique
#print axioms issueAbove
end R5WDescent
