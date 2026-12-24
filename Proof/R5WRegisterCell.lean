import R5WChooseTransfer

/-! Reindex the bad-start certificate of R5WChoose.Sheet.certAt by a
varying history. Only the membership test changes. -/
set_option autoImplicit false
namespace R5WRegister
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder E] {C : Events V E} [LinearOrder K]
  {T : E → Fibre H K S} {A : Raw (Tests V)} {n : ℕ}

theorem certAt (h : letI := numOrder H; KeyDecode.Numbers A)
    {T : X → Fibre H K S} {x : X → Old V} (v : Term Γ (old ∘ x))
    {a : X → Label H}
    (insideF : Def V (up Γ old) (fun z => (T z.1).member z.2 ∧ (T z.1).name z.2 = a z.1))
    (less : Def V (up (up Γ old) old)
      (fun z => (T z.1.1).key z.1.2 < (T z.1.1).key z.2)) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
      Def V (up Γ old) (fun z => ∃ d, Represents H z.2 d ∧
        (T z.1).candidate D (a z.1) d ∧ d ⊥ = x z.1) := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  have start := at_def H (g := Prod.snd) (j := fun _ => ⊥) (r := x ∘ Prod.fst)
    (Term.snd Γ old) (Term.const _) (v.fst old)
  have g : Term (up Γ (old (V := V))) (fun z => z.2.val) := Term.snd _ _
  have dom : Def V (up Γ (old (V := V))) (fun z => Graph.OnDomain (part V) z.2 (NatPlus.wObj H)) :=
    HullCatalog.on_def H (x := Prod.snd) (y := fun _ => NatPlus.wObj H) g (Term.const _)
  have inside : Def V (up Γ (old (V := V))) (fun z => ∀ j r, At H z.2 j r →
      (T z.1).member r ∧ (T z.1).name r = a z.1) := by
    refine allNum H ?_
    intro Y Δ π m j u
    refine allOld H ?_
    intro Z Θ ρ n r v
    have k := m.trans n
    refine (at_def H (g := fun z => (π (ρ z)).2) (j := j ∘ ρ) (r := r)
      (k.term g) (n.term u) v).imp ?_
    apply insideF.comp (fun z => ((π (ρ z)).1,r z))
    rintro _ (rfl|⟨⟨l,hl⟩,rfl⟩)
    · exact v
    exact k.term ((show Term Γ l from .inl hl).fst old)
  have desc : Def V (up Γ (old (V := V))) (fun z => ∀ j k, j < k → ∀ r s, At H z.2 j r → At H z.2 k s →
      (T z.1).key s < (T z.1).key r) := by
    refine allNum H ?_
    intro Y Δ π m j u
    refine allNum H ?_
    intro Z Θ ρ n k v
    refine (Def.mem (n.term u) v).imp ?_
    refine allOld H ?_
    intro W Λ σ b r wr
    refine allOld H ?_
    intro J Ξ τ c s l
    let d := b.trans c
    let f := (m.trans n).trans d
    let G := fun x => (π (ρ (σ (τ x)))).2
    refine (at_def H (g := G) (j := j ∘ ρ ∘ σ ∘ τ) (r := r ∘ τ)
      (f.term g) (d.term (n.term u)) (c.term wr)).imp ?_
    refine (at_def H (g := G) (j := k ∘ σ ∘ τ) (r := s) (f.term g) (d.term v) l).imp ?_
    apply less.comp (fun z => (((π (ρ (σ (τ z)))).1,s z),r (τ z)))
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨o,ho⟩,rfl⟩⟩,rfl⟩)
    · exact c.term wr
    · exact l
    exact f.term ((show Term Γ o from .inl ho).fst old)
  apply (dom.and (start.and (inside.and desc))).congr
  rintro ⟨z,g⟩
  constructor
  · rintro ⟨onD,root,mem,strict⟩
    choose v atV uniq using fun n => onD.2 _ (NatPlus.mem H n)
    have rep : Represents H g v := ⟨onD, fun n y =>
      ⟨fun m => (uniq n y m).symm,fun eq => eq ▸ atV n⟩⟩
    exact ⟨v,rep,⟨adm.symm ▸ (show Admissible H v from ⟨g,rep⟩),
      fun n => mem n _ (atV n),fun {j k} l => strict j k l _ _ (atV j) (atV k)⟩,(rep.2 _ _).mp root⟩
  rintro ⟨v,⟨onD,read⟩,⟨_,mem,strict⟩,eq⟩
  refine ⟨onD,(read _ _).mpr eq,fun j r a => ?_,fun j k l r s u w => ?_⟩
  · rw [← (read j r).mp a]; exact mem j
  rw [← (read j r).mp u,← (read k s).mp w]; exact strict l

theorem badAt (h : letI := numOrder H; KeyDecode.Numbers A)
    {T : X → Fibre H K S} {x : X → Old V} (v : Term Γ (old ∘ x))
    {a : X → Label H}
    (insideF : Def V (up Γ old) (fun z => (T z.1).member z.2 ∧ (T z.1).name z.2 = a z.1))
    (less : Def V (up (up Γ old) old)
      (fun z => (T z.1.1).key z.1.2 < (T z.1.1).key z.2)) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
      Def V Γ (fun z => (T z).bad D (a z) (x z)) := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  apply ((certAt h v insideF less D adm).ex (olds H)).congr
  intro z
  constructor
  · exact fun ⟨_,d,_,c,q⟩ => ⟨d,c,q⟩
  rintro ⟨d,c,q⟩
  have b := c.1
  rw [adm] at b
  obtain ⟨g,r⟩ := b
  exact ⟨g,d,r,c,q⟩

structure Field (Γ : Set (X → U)) (B : X → Fibre H K S) : Prop where
  mem : Def V (up Γ old) (fun z => (B z.1).member z.2)
  label : Eval V (up Γ old) mark (fun z => tag ((B z.1).name z.2))
  less : Def V (up (up Γ old) old) (fun z => (B z.1.1).key z.1.2 < (B z.1.1).key z.2)

namespace Field
variable {B : X → Fibre H K S} {a : X → Label H} {x : X → Old V}
  (w : Field Γ B)
include w

theorem comp {Y : Type} {Δ : Set (Y → U)} (π : Y → X) (m : Map Δ Γ π) :
    Field Δ (B ∘ π) := by
  have l : Map (up Δ old) (up Γ old) (fun z : Y × Old V => (π z.1,z.2)) := by
    rintro _ (rfl|⟨j,rfl⟩)
    · exact Term.snd _ _
    exact (m.term (.inl j.property)).fst old
  refine ⟨w.mem.comp _ l,w.label.comp _ l,?_⟩
  apply w.less.comp (fun z : (Y × Old V) × Old V => ((π z.1.1,z.1.2),z.2))
  rintro _ (rfl|⟨j,rfl⟩)
  · exact Term.snd _ _
  exact (l.term (.inl j.property)).fst old

theorem name (v : Term Γ (old ∘ x)) : Eval V Γ mark (fun z => tag ((B z).name (x z))) := by
  apply w.label.comp (fun z => (z,x z))
  rintro _ (rfl|⟨j,rfl⟩)
  · exact v
  exact .inl j.property

theorem bad (h : letI := numOrder H; KeyDecode.Numbers A) (v : Term Γ (old ∘ x))
    (q : Eval V Γ mark (fun z => tag (a z))) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
      Def V Γ (fun z => (B z).bad D (a z) (x z)) := by
  letI := numOrder H
  letI := numBot (H := H) h
  exact badAt h v (w.mem.and (((q.fst old).bind (bounded H) w.label).congr
    fun _ => (strict_tag H).injective.eq_iff)) w.less

theorem hit (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (p : Ranking H) (v : Term Γ (old ∘ x)) (q : Eval V Γ mark (fun z => tag (a z))) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
      Def V Γ (fun z => Occurs D p A (B z) (a z) (x z)) := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  let Y := X × Num V
  let Θ := up Γ (nat (V := V))
  let f := fun z : Y => B z.1
  let b := fun z : Y => a z.1
  refine Def.ex (S := fun z : Y => (greedy D p (f z) (b z)).Reach H A z.2 (x z.1))
    ?_ (numbers H)
  refine R5WChoose.Rule.low (r := fun z => greedy D p (f z) (b z)) ?_ names h
    (i := Prod.snd) (y := x ∘ Prod.fst) (Term.snd Γ nat) (v.fst nat)
  have s := w.comp Prod.fst (Map.fst Γ (nat (V := V)))
  have l := s.comp Prod.fst (Map.fst Θ (old (V := V)))
  have m := l.comp Prod.fst (Map.fst _ (old (V := V)))
  constructor
  · refine opt_def p (P := fun z : Y × Old V => (f z.1).bad D (b z.1))
      (y := Prod.snd) (Term.snd _ _) ?_
    exact m.bad h (x := Prod.snd) (a := fun z => b z.1.1) (Term.snd _ _)
      (((q.fst nat).fst old).fst old) D adm
  refine opt_def p (P := fun z : (Y × Old V) × Old V => BelowBad D (f z.1.1)
    (b z.1.1) z.1.2) (y := Prod.snd) (Term.snd _ _) ?_
  refine ((m.comp Prod.fst (Map.fst _ old)).bad h (x := Prod.snd) (a := fun z => b z.1.1.1)
    (Term.snd _ _) ((((q.fst nat).fst old).fst old).fst old) D adm).and ?_
  apply s.less.comp (fun z : ((Y × Old V) × Old V) × Old V => ((z.1.1.1,z.2),z.1.1.2))
  rintro _ (rfl|⟨⟨_,rfl|⟨j,rfl⟩⟩,rfl⟩)
  · exact ((Term.snd Θ old).fst old).fst old
  · exact Term.snd _ _
  exact (((show Term Θ j.val from .inl j.property).fst old).fst old).fst old
end Field
end R5WRegister
