import R5WChoose

/-! Uniformly bounded merge over all labels, including the no-parent label. -/
set_option autoImplicit false
namespace R5WChoose
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder E] {C : Events V E} [LinearOrder K]
  {T : E → Fibre H K S} {β : E → Label H} {A : Raw (Tests V)}
namespace TableData
variable (w : TableData C T)
include w

theorem query (h : letI := numOrder H; KeyDecode.Numbers A) {e : X → E}
    {x : X → Old V} {a : X → Label H} (u : Term Γ (C.code ∘ e)) (v : Term Γ (old ∘ x))
    (q : Eval V Γ mark (fun z => tag (a z))) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
      Def V Γ (fun z => (T (e z)).bad D (a z) (x z)) := by
  letI := numOrder H
  letI := numBot (H := H) h
  exact Sheet.badAt h u v (w.atName (e := e ∘ Prod.fst) (x := Prod.snd) (a := a ∘ Prod.fst)
    (u.fst old) (Term.snd _ _) (q.fst old)) w.less

theorem cell (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (p : Ranking H) {e : X → E} {x : X → Old V} {a : X → Label H}
    (t : Term Γ (C.code ∘ e)) (v : Term Γ (old ∘ x)) (q : Eval V Γ mark (fun z => tag (a z))) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
    Def V Γ (fun z => Occurs D p A (T (e z)) (a z) (x z)) := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  let f := fun z : X × Num V => e z.1
  let b := fun z : X × Num V => a z.1
  refine Def.ex (S := fun z : X × Num V => (greedy D p (T (f z)) (b z)).Reach H A z.2 (x z.1))
    ?_ (numbers H)
  refine Rule.low (r := fun z => greedy D p (T (f z)) (b z)) ?_ names h
    (i := Prod.snd) (y := x ∘ Prod.fst) (Term.snd Γ nat) (v.fst nat)
  let Θ := up Γ (nat (V := V))
  let Y := X × Num V
  have s : Term Θ (C.code ∘ f) := t.fst nat
  have l : Eval V Θ mark (fun z => tag (b z)) := q.fst nat
  constructor
  · refine opt_def p (P := fun z : Y × Old V => (T (f z.1)).bad D (b z.1))
      (y := Prod.snd) (Term.snd _ _) ?_
    exact w.query h (e := fun z : (Y × Old V) × Old V => f z.1.1) (x := Prod.snd)
      (a := fun z => b z.1.1) ((s.fst old).fst old) (Term.snd _ _) ((l.fst old).fst old) D adm
  refine opt_def p (P := fun z : (Y × Old V) × Old V => BelowBad D (T (f z.1.1))
    (b z.1.1) z.1.2) (y := Prod.snd) (Term.snd _ _) ?_
  let g := fun z : ((Y × Old V) × Old V) × Old V => f z.1.1.1
  have j := ((s.fst (old (V := V))).fst (old (V := V))).fst (old (V := V))
  exact (w.query h (e := g) (x := Prod.snd) (a := fun z => b z.1.1.1) j (Term.snd _ _)
    (((l.fst old).fst old).fst old) D adm).and
    ((Sheet.fixed (w.pool ⊥)).lt (e := g) (x := Prod.snd) (y := fun z => z.1.1.2) j (Term.snd _ _)
      (((Term.snd Θ old).fst old).fst old))

theorem taken (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (p : Ranking H) (b : Sheet C T β) {kept : O H → E → Prop}
    (k : Def V (up {C.code} mark) (fun z => kept z.2 z.1)) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
    Def V (up {C.code} old) (fun z => Taken D p A T β kept z.1 z.2) := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  refine (occurs_def names h b p D adm).or (exOrd ?_)
  intro Y Δ π m a v
  have t : Term {C.code} C.code := .inl rfl
  have q : Eval V Δ mark (fun z => tag (↑(a z) : Label H)) :=
    HullTriangle.next_def (x := a ∘ Prod.fst) (y := Prod.snd) (v.fst mark) (Term.snd _ _)
  refine Def.and ?_ (w.cell names h p (e := fun z => (π z).1) (x := fun z => (π z).2)
    (a := fun z => ↑(a z)) (m.term (t.fst old)) (m.term (Term.snd _ _)) q D adm)
  apply k.comp (fun z => ((π z).1,a z))
  rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
  · exact v
  obtain rfl : j = C.code := hj
  exact m.term (t.fst old)
end TableData

omit [LinearOrder E] in
/-- No constraint on the flag at a failed cell is needed for the floor. -/
theorem floor (h : letI := numOrder H; KeyDecode.Numbers A)
    (p : Ranking H) (T : E → Fibre H K S) (β : E → Label H) (kept : O H → E → Prop) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ D, (∀ e, (∃ a v, (T e).candidate D a v) → (T e).leastBad D (β e)) →
      ∀ e y, Taken D p A T β kept e y → β e ≤ (T e).name y := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D low e y m
  have atName (a) (b : Occurs D p A (T e) a y) : β e ≤ (T e).name y := by
    have bad := hit_bad h p _ _ _ D b
    obtain ⟨d,ok,q⟩ := bad
    rw [← q,(ok.2.1 _).2]
    exact (low e ⟨_,d,ok⟩).2 a y ⟨d,ok,q⟩
  exact m.elim (atName _) fun ⟨_,_,b⟩ => atName _ b

variable {ex : Bool} {i : ℕ}

/-- Full initial output, merge and floor with actual old shifts. `inter` is
the recurrence of the given preselection sets and is independent of any
witness for a best column. -/
theorem assemble (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A) (mix : NatPlus.Mixed M.toHeadData A)
    {T : E → Fibre M.toHeadData K S} (w : TableData C T) (p : Ranking M.toHeadData)
    (s : Traces M T p) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∃ D : Tails (Num V) (Old V), ∃ β d, D.admissible = Admissible M.toHeadData ∧
      D.shift = (PA.numbers A).plus ∧ Nonempty (FirstNames M.toHeadData C β) ∧ Readable C d ∧
      ∀ kept : O M.toHeadData → E → Prop,
        Def V (up {C.code} mark) (fun z => kept z.2 z.1) →
        Def V (up {C.code} old) (fun z => Taken D p A T β kept z.1 z.2) ∧
        ((∀ e, Nonempty (Set.Iio e) → ∀ r, (T e).member r ↔ ∀ g, g < e → Taken D p A T β kept g r) →
          ∃ c : Carrier T, c.chosen = Taken D p A T β kept ∧ Initial C c β D p d ∧
            ∀ e r, c.chosen e r → β e ≤ (T e).name r) := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  obtain ⟨D,adm,shift⟩ := R5WLogic.old_tails names h mix
  obtain ⟨β,d,b,q,read,low,init⟩ := prepare names h w s D adm
  refine ⟨D,β,d,adm,shift,b,read,fun kept k => ⟨w.taken names h p q k D adm,fun inter => ?_⟩⟩
  obtain ⟨c,eq⟩ := merge h p T β kept D inter
  refine ⟨c,eq,init kept c eq,?_⟩
  rw [eq]
  exact floor h p T β kept D low

#print axioms TableData.cell
#print axioms TableData.taken
#print axioms floor
#print axioms assemble
end R5WChoose
