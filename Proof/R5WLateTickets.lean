import R5WLateInduction

/-! 以旧配对写入票据和侧别。无效输入统一重定向到区间内一张实票。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5WLate
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local HeadClock R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open R5WArrivals R5WChart
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {Γ : Set (X → U)}
  {n : ℕ} {M : Thin.Model true (n+1) V}
  {B : Rows M.toHeadData} {F : Source M.toHeadData n B.Occ} {t : Event F}

def sideObj (H : HeadData V) (b : Bool) : Old V :=
  if b then NatPlus.wObj H else obj H (zero H)

theorem side_inj (H : HeadData V) : Injective (sideObj H) := by
  have ne : NatPlus.wObj H ≠ obj H (zero H) := by
    intro h
    have q := NatPlus.mem H (R5WRegister.num H 0)
    rw [h] at q
    exact HeadClock.empty H _ q
  intro b c h
  cases b <;> cases c <;> simp_all [sideObj]

def ticket (H : HeadData V) (x : Old V) (i : Num V) (a : Bool) :=
  NameCode.pair H (NameCode.pair H x (OldInduction.old H i)) (sideObj H a)

theorem ticket_def {x y : X → Old V} {i : X → Num V} (v : Term H Γ (old ∘ x))
    (w : Term H Γ (nat ∘ i)) (u : Term H Γ (old ∘ y)) (b : Bool) :
    Def H Γ (fun z => ticket H (x z) (i z) b = y z) := by
  let h := fun z => NameCode.pair H (x z) (OldInduction.old H (i z))
  suffices q : Def H Γ (fun z => ∃ r, h z = r ∧ NameCode.pair H r (sideObj H b) = y z) by
    exact q.congr fun z => ⟨fun ⟨_,e,t⟩ => by rw [← e] at t;exact t,fun a => ⟨_,rfl,a⟩⟩
  refine R5WFreeze.Safe.exOld H ?_
  intro Y Δ π m r l
  refine Def.and ?_ ?_
  · exact (R5WFreeze.Safe.pair_old_def (x := x ∘ π) (y := OldInduction.old H ∘ i ∘ π)
      (z := r) l (m.term v) (m.term w)).congr fun _ => (NameCode.pair_eq (H := H)).symm
  exact (R5WFreeze.Safe.pair_old_def (x := r) (y := fun _ => sideObj H b)
    (z := y ∘ π) (m.term u) l (.const H (.old (sideObj H b).property))).congr fun _ =>
    (NameCode.pair_eq (H := H)).symm

abbrev Item (B : Rows H) := B.Occ × Bool

def Fits (a : Item B) (x : Old V) (i : Num V) (b : Bool) := a.1.val = (x,i) ∧ a.2 = b

structure Route (F : Source M.toHeadData n B.Occ) (t : Event F) where
  pick : Old V → Item B
  good : ∀ z, paid F (pick z).1 (pick z).2 < t
  cover : ∀ x b, paid F x b < t → ∃ z, pick z = (x,b)
  test : ∀ b, Test M.toHeadData (up (up {old} old) nat)
    (fun z => Fits (pick z.1.1) z.1.2 z.2 b)

theorem route (names : BareRun.Named M.toHeadData) (q : Old V → Num V → Bool → Prop)
    (test : ∀ b, Test M.toHeadData (up {old} nat) (fun z => q z.1 z.2 b))
    (ok : ∀ r i b, q r i b ↔ ∃ a : B.active r i, paid F ⟨(r,i),a⟩ b < t)
    (x : B.Occ) (a : Bool) (small : paid F x a < t) : Nonempty (Route F t) := by
  classical
  let H := M.toHeadData
  let hit := fun z r i b => q r i b ∧ ticket H r i b = z
  let use := fun z => ∃ r i b, hit z r i b
  let pick : Old V → Item B := fun z => if h : use z then
    (⟨(h.choose,h.choose_spec.choose),((ok ..).mp h.choose_spec.choose_spec.choose_spec.1).choose⟩,
      h.choose_spec.choose_spec.choose) else (x,a)
  have spec (z) (h : use z) : hit z (pick z).1.val.1 (pick z).1.val.2 (pick z).2 := by
    simp only [pick,dif_pos h]
    exact h.choose_spec.choose_spec.choose_spec
  have force {z r i b} (p : hit z r i b) : Fits (pick z) r i b := by
    have y := spec z ⟨r,i,b,p⟩
    obtain ⟨e,f⟩ := NameCode.pair_inj (y.2.trans p.2.symm)
    obtain ⟨u,v⟩ := NameCode.pair_inj e
    exact ⟨Prod.ext u (OldInduction.old_inj H v),side_inj H f⟩
  refine ⟨pick,?_,?_,?_⟩
  · intro z
    by_cases h : use z
    · obtain ⟨_,r⟩ := (ok ..).mp (spec z h).1
      exact r
    simp only [pick,dif_neg h]
    exact small
  · intro y b l
    have s := force (z := ticket H y.val.1 y.val.2 b) (r := y.val.1) (i := y.val.2) (b := b)
      ⟨(ok ..).mpr ⟨y.property,l⟩,rfl⟩
    exact ⟨_,Prod.ext (Subtype.ext s.1) s.2⟩
  intro b
  have d : Var {old} (old (V := V)) := rfl
  have obs {Y : Type} {Δ : Set (Y → U)} {z r : Y → Old V} {i : Y → Num V}
      (u : Var Δ (old ∘ z)) (v : Var Δ (old ∘ r)) (w : Var Δ (nat ∘ i)) (b : Bool) :
      Test H Δ (fun y => hit (z y) (r y) (i y) b) :=
    (lift₂ (x := r) (y := i) (test b) v w).and (.ofDef (ticket_def (x := r) (y := z)
      (i := i) (v.term H) (w.term H) (u.term H) b))
  have existsHit : Test H {old} use := by
    refine (ctx names (objects H)).exObj ?_
    intro Y Δ c π m r u
    refine c.exNum ?_
    intro Z Θ _ ρ f i v
    have p := obs (z := π ∘ ρ) (r := r ∘ ρ) (i := i) ((m.trans f).var d) (f.var u) v
    exact ((p false).or (p true)).congr fun _ => Bool.exists_bool.symm
  let Δ := up (up {old (V := V)} (old (V := V))) (nat (V := V))
  have u : Var Δ (fun z => old z.1.1) := (d.fst _).fst _
  have v : Var Δ (fun z => old z.1.2) := (Var.snd _ _).fst _
  have w : Var Δ (fun z => nat z.2) := Var.snd _ _
  have defaultFit : Def H Δ (fun z => Fits (B := B) (x,a) z.1.2 z.2 b) := by
    refine (((Def.eq (Term.const H (.old x.val.1.property)) (v.term H)).and
      (Def.eq (Term.const H (.old (OldInduction.old H x.val.2).property)) (w.term H))).and
      (Def.constProp H (a = b))).congr fun z => ?_
    exact and_congr (by rw [Prod.ext_iff];exact and_congr Subtype.val_inj (Subtype.val_inj (a := x.val.2) (b := z.2))) Iff.rfl
  have p := obs (z := fun z => z.1.1) (r := fun z => z.1.2) (i := Prod.snd) u v w b
  refine (p.or ((lift₁ (x := fun z => z.1.1) existsHit u).neg.and (.ofDef defaultFit))).congr ?_
  rintro ⟨⟨z,r⟩,i⟩
  by_cases h : use z
  · refine ⟨fun p => force (p.resolve_right (fun k => k.1 h)),fun p => .inl ?_⟩
    have s := spec z h
    rw [p.1,p.2] at s
    exact s
  exact ⟨fun p => by rw [show pick z = (x,a) from dif_neg h]; exact (p.resolve_left
    (fun f => h ⟨_,_,_,f⟩)).2,fun p => .inr ⟨h,by rw [show pick z = (x,a) from dif_neg h] at p;exact p⟩⟩
end
end R5WLate
