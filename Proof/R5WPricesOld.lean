import R5WPricesSlice

/-! Read the group graph from a single ticket. A local order need not be
exhausted by the occurrences in this run. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WPrices
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WChanges R5WChart Classical
open HeadClock R5WRegister R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A C B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : Nat} {D : R5WCode.Decoder n} [LinearOrder A] [LinearOrder C] [LinearOrder B]
  {P : R5WKeys.Parts H A B} {F : Alphabet A C} {Y : Rows H}
  {x : X → Old V} {i j : X → Num V}

structure Letters (P : R5WKeys.Parts H A B) (F : Alphabet A C) where
  code : C → Old V
  inj : Injective code
  read : ∀ d, ∀ {T : Type} {Δ : Set (T → U)} {r y : T → Old V} {a : T → Num V},
    Term H Δ (old ∘ r) → Calc H Δ a → Term H Δ (old ∘ y) →
    Def H Δ (fun z => code (F.strip d (P.height (r z) (a z))) = y z)

variable (a : Audit R D P F Y) (b : Letters P F)

def partAt (d : Nat) (r : Old V) (k : Num V) :=
  F.slot R (normal R D H P.height r (R.S k)) d (offset R D a.names a.test d r (R.S k))

def Letter (c : WithBot C) (y : Old V) := ∃ v : C, c = ↑v ∧ b.code v = y

theorem part_def {y : X → Old V} (d : Nat) (t : Term H Γ (old ∘ x)) (l : Calc H Γ i)
    (u : Calc H Γ j) (v : Term H Γ (old ∘ y)) :
    Def H Γ (fun z => Letter b (partAt a d (x z) (i z) (j z)) (y z)) := by
  have k := R5WKeys.apply_test R a.names Raw.PR.id.succ l
  have w := R5WKeys.sum_test R a.names (offset_def R D a.names a.test d t k) u
  have h := level R D a.names a.test d t k w
  have p := b.read d t (index_def R D a.names t k w) v
  apply (h.and p).congr
  intro z
  simp only [Letter,partAt,Alphabet.slot,Alphabet.extract,form,Alphabet.lo]
  split <;> simp only [WithBot.coe_le_coe,WithBot.map_coe,WithBot.not_coe_le_bot,if_false,
    WithBot.bot_ne_coe,false_and,exists_false]
  split <;> rename_i h <;> simp [h]

variable {J : Type} [LinearOrder J] {M : R5WClock.LocalOrder H J}

/-- The code of a word reads its letters by internal index. -/
structure Book (b : Letters P F) (M : R5WClock.LocalOrder H J) where
  row : J → Num V → WithBot C
  inj : Injective row
  lt : ∀ x y, x < y ↔ Diff (row x) (row y)
  atCode : ∀ x i y, At H (M.code x) i y ↔ Letter b (row x i) y

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem letter_ext {c d : WithBot C} (h : ∀ y, Letter b c y ↔ Letter b d y) : c = d := by
  cases c using WithBot.recBotCoe with
  | bot =>
    cases d using WithBot.recBotCoe with
    | bot => rfl
    | coe t =>
      obtain ⟨_,e,_⟩ := (h _).mpr ⟨t,rfl,rfl⟩
      exact (WithBot.bot_ne_coe e).elim
  | coe t =>
    obtain ⟨v,e,l⟩ := (h _).mp ⟨t,rfl,rfl⟩
    rw [e,b.inj l]

/- Restrict a pointwise test to the old pair carried by an occurrence. -/
omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem ticket_test (Y : Rows H) (Q : Old V → Num V → Old V → Prop)
    (small : BoundedDef.Def V (up (up {old} nat) old) (fun z => Q z.1.1 z.1.2 z.2)) :
    BoundedDef.Def V (up {fun x => (Y.ticket x).val} old)
      (fun z => Q z.1.val.1 z.1.val.2 z.2) := by
  let code := fun x => (Y.ticket x).val
  let Δ := up {code} (old (V := V))
  let Θ := up (up Δ (old (V := V))) (nat (V := V))
  let Z := ((Y.Occ × Old V) × Old V) × Num V
  have t : BoundedDef.Term {code} code := .inl rfl
  have p : BoundedDef.Def V Θ (fun z => NameCode.pair H z.1.2 (OldInduction.old H z.2) = Y.ticket z.1.1.1) :=
    Rows.pair_def (Γ := Θ) (r := fun z => z.1.2) (i := Prod.snd) (z := fun z => Y.ticket z.1.1.1)
      (((t.fst _).fst _).fst _) ((BoundedDef.Term.snd _ _).fst _) (BoundedDef.Term.snd _ _)
  have q : BoundedDef.Def V Θ (fun z => Q z.1.2 z.2 z.1.1.2) := by
    apply small.comp (fun z : Z => ((z.1.2,z.2),z.1.1.2))
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨f,h⟩,rfl⟩⟩,rfl⟩)
    · exact ((BoundedDef.Term.snd _ _).fst _).fst _
    · exact BoundedDef.Term.snd _ _
    obtain rfl : f = old := h
    exact (BoundedDef.Term.snd _ _).fst _
  refine (((p.and q).ex (BoundedDef.numbers H)).ex (BoundedDef.olds H)).congr ?_
  rintro ⟨⟨⟨r,i⟩,w⟩,y⟩
  refine ⟨?_,fun h => ⟨r,i,rfl,h⟩⟩
  rintro ⟨s,j,h,l⟩
  obtain ⟨u,e⟩ := NameCode.pair_inj h
  change s = r at u
  subst s
  obtain rfl : j = i := OldInduction.old_inj H e
  exact l

def GraphAt (d : Nat) (r : Old V) (k : Num V) (g : Old V) :=
  ∀ i y, At H g i y ↔ Letter b (partAt a d r k i) y

theorem graph_def (d : Nat) : BoundedDef.Def V (up (up {old} nat) old)
    (fun z => GraphAt a b d z.1.1 z.1.2 z.2) := by
  let Δ := up (up {old (V := V)} (nat (V := V))) (old (V := V))
  let Z := (((Old V × Num V) × Old V) × Num V) × Old V
  have w : Term H {old} (old (V := V)) := .inl rfl
  have p := part_def a b d (Γ := up (up Δ nat) old) (x := fun z : Z => z.1.1.1.1)
    (i := fun z => z.1.1.1.2) (j := fun z => z.1.2) (y := Prod.snd)
    ((((w.fst nat).fst old).fst nat).fst old)
    (Eval.number H ((((Term.snd H _ _).fst _).fst _).fst _))
    (Eval.number H ((Term.snd H _ _).fst _)) (Term.snd H _ _)
  have q : Def H (up (up Δ nat) old) (fun z => At H z.1.1.2 z.1.2 z.2) :=
    Safe.entry_old_def (x := fun z : Z => OldInduction.old H z.1.2)
      (y := Prod.snd) (z := fun z => z.1.1.2) (((Term.snd H _ _).fst _).fst _)
        ((Term.snd H _ _).fst _) (Term.snd H _ _)
  exact (((q.iff p).all (olds H)).all (numbers H)).forget

theorem Book.read (c : Book b M) (i : Fin (n+1)) (g : Y.Occ → J)
    (rep : ∀ x, c.row (g x) = a.tails x i) :
    BoundedDef.Eval V {fun x => (Y.ticket x).val} old (fun x => M.code (g x)) := by
  have t := ticket_test Y _ (graph_def a b (n-i.val))
  have u := M.le_def (Γ := up {fun x => (Y.ticket x).val} old) (u := Prod.snd) (v := Prod.snd)
    (BoundedDef.Term.snd _ _) (BoundedDef.Term.snd _ _)
  refine (u.and t).congr ?_
  rintro ⟨x,y⟩
  change M.LECode y y ∧ GraphAt a b (n-i.val) x.val.1 x.val.2 y ↔ M.code (g x) = y
  constructor
  · rintro ⟨⟨j,_,rfl,_,_⟩,h⟩
    apply congrArg M.code
    apply c.inj
    rw [rep]
    funext s
    exact letter_ext b fun v => (h s v).symm.trans (c.atCode j s v)
  rintro rfl
  refine ⟨M.le_code.mpr le_rfl,fun s v => ?_⟩
  rw [c.atCode,rep];rfl
end
end R5WPrices
