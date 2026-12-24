import R5WDescentInitial

/-! Bad-start tests for a moving fibre, extending R5WDescent.Pool.bit. -/
set_option autoImplicit false
namespace R5WChoose
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder E] {C : Events V E} [LinearOrder K]
  {T : E → Fibre H K S} {β : E → Label H} {A : Raw (Tests V)}

structure Sheet (C : Events V E) (T : E → Fibre H K S) (β : E → Label H) : Prop where
  member : Def V (up {C.code} old) (fun z => (T z.1).member z.2 ∧ (T z.1).name z.2 = β z.1)
  less : Def V (up (up {C.code} old) old)
    (fun z => (T z.1.1).key z.1.2 < (T z.1.1).key z.2)

namespace Sheet
variable (w : Sheet C T β)

theorem fixed {a : Label H} (q : Pool C T a) : Sheet C T (fun _ => a) := ⟨q.member,q.less⟩

include w in
theorem lt {e : X → E} {x y : X → Old V} (t : Term Γ (C.code ∘ e))
    (u : Term Γ (old ∘ x)) (v : Term Γ (old ∘ y)) :
    Def V Γ (fun z => (T (e z)).key (x z) < (T (e z)).key (y z)) := by
  apply w.less.comp (fun z => ((e z,x z),y z))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩)
  · exact v
  · exact u
  obtain rfl : j = C.code := hj
  exact t

theorem certAt (h : letI := numOrder H; KeyDecode.Numbers A)
    {e : X → E} {x : X → Old V} (t : Term Γ (C.code ∘ e)) (v : Term Γ (old ∘ x))
    {a : X → Label H}
    (insideF : Def V (up Γ old) (fun z => (T (e z.1)).member z.2 ∧ (T (e z.1)).name z.2 = a z.1))
    (less : Def V (up (up {C.code} old) old)
      (fun z => (T z.1.1).key z.1.2 < (T z.1.1).key z.2)) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
      Def V (up Γ old) (fun z => ∃ d, Represents H z.2 d ∧
        (T (e z.1)).candidate D (a z.1) d ∧ d ⊥ = x z.1) := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  have start := at_def H (g := Prod.snd) (j := fun _ => ⊥) (r := x ∘ Prod.fst)
    (Term.snd Γ old) (Term.const _) (v.fst old)
  have g : Term (up Γ (old (V := V))) (fun z => z.2.val) := Term.snd _ _
  have dom : Def V (up Γ (old (V := V))) (fun z => Graph.OnDomain (part V) z.2 (NatPlus.wObj H)) :=
    HullCatalog.on_def H (x := Prod.snd) (y := fun _ => NatPlus.wObj H) g (Term.const _)
  have inside : Def V (up Γ (old (V := V))) (fun z => ∀ j r, At H z.2 j r →
      (T (e z.1)).member r ∧ (T (e z.1)).name r = a z.1) := by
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
      (T (e z.1)).key s < (T (e z.1)).key r) := by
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
    apply less.comp (fun z => ((e (π (ρ (σ (τ z)))).1,s z),r (τ z)))
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨o,ho⟩,rfl⟩⟩,rfl⟩)
    · exact c.term wr
    · exact l
    obtain rfl : o = C.code := ho
    exact f.term (t.fst old)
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
    {e : X → E} {x : X → Old V} (t : Term Γ (C.code ∘ e)) (v : Term Γ (old ∘ x))
    {a : X → Label H}
    (insideF : Def V (up Γ old) (fun z => (T (e z.1)).member z.2 ∧ (T (e z.1)).name z.2 = a z.1))
    (less : Def V (up (up {C.code} old) old)
      (fun z => (T z.1.1).key z.1.2 < (T z.1.1).key z.2)) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
      Def V Γ (fun z => (T (e z)).bad D (a z) (x z)) := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  apply ((certAt h t v insideF less D adm).ex (olds H)).congr
  intro z
  constructor
  · exact fun ⟨_,d,_,c,q⟩ => ⟨d,c,q⟩
  rintro ⟨d,c,q⟩
  have b := c.1
  rw [adm] at b
  obtain ⟨g,r⟩ := b
  exact ⟨g,d,r,c,q⟩

include w in
theorem bad (h : letI := numOrder H; KeyDecode.Numbers A)
    {e : X → E} {x : X → Old V} (t : Term Γ (C.code ∘ e)) (v : Term Γ (old ∘ x)) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
      Def V Γ (fun z => (T (e z)).bad D (β (e z)) (x z)) := by
  letI := numOrder H
  letI := numBot (H := H) h
  refine badAt h (a := β ∘ e) t v ?_ w.less
  apply w.member.comp (fun z : X × Old V => (e z.1,z.2))
  rintro _ (rfl|⟨⟨l,hl⟩,rfl⟩)
  · exact Term.snd _ _
  obtain rfl : l = C.code := hl
  exact t.fst old
end Sheet

theorem minValue {P : Old V → Prop} (p : Def V {old} P) (e : ∃ h, P h)
    {v : Old V → O H} (w : Eval V {old} mark v) :
    ∃ g, P g ∧ ∀ t, P t → v g ≤ v t := by
  have q : Def V {mark} (fun a : O H => ∃ g, P g ∧ v g = a) := by
    have t : Def V (up {mark} old) (fun z : O H × Old V => P z.2 ∧ v z.2 = z.1) := by
      apply ((p.fst mark).and w).comp (fun z : O H × Old V => (z.2,z.1))
      rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
      · exact (show Term {mark} (mark (H := H)) from .inl rfl).fst old
      obtain rfl : j = old := hj
      exact Term.snd _ _
    exact t.ex (olds H)
  obtain ⟨h,ph⟩ := e
  obtain ⟨_,⟨g,pg,rfl⟩,mn⟩ := least_ord q ⟨_,h,ph,rfl⟩
  exact ⟨g,pg,fun t pt => le_of_not_gt fun lt => mn _ lt ⟨t,pt,rfl⟩⟩

theorem minimum (p : Ranking H) {P : Old V → Prop} (small : Def V {old} P) (q : ∃ r, P r) :
    ∃ g, P g ∧ ∀ t, P t → p.rank g ≤ p.rank t := by
  obtain ⟨g,pg,l⟩ := minValue small q p.sizeDef
  have eq : Def V {old} (fun t => p.size t = p.size g) := by
    apply Def.comp p.sizeDef (fun t => (t,p.size g))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact Term.const (mark (p.size g))
    obtain rfl : j = old := hj
    exact .inl rfl
  obtain ⟨k,⟨hk,ek⟩,low⟩ := minValue (small.and eq) ⟨g,pg,rfl⟩ p.codeDef
  refine ⟨k,hk,fun t ht => ?_⟩
  rw [Ranking.rank,Ranking.rank,Prod.Lex.le_iff,ofLex_toLex,ofLex_toLex,ek]
  exact (l t ht).lt_or_eq.imp_right fun a => ⟨a,low t ⟨ht,a.symm⟩⟩

#print axioms Sheet.bad
#print axioms minimum
end R5WChoose
