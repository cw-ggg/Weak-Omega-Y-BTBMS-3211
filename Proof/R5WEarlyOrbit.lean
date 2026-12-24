import R5WEarlyStage

/-! 同一反射层上取带时标的实选行。只须在真实行上刻画后继。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WEarly
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R5WArrivals R5WLogic R5WChoose R5WDescent R5WRegister
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)} {n : ℕ} {M : Thin.Model true (n+1) V}
  {A : Raw (Tests V)} {Q : Num V → Old V → Prop}

noncomputable def state (H : HeadData V) (i : Num V) (x : Old V) :=
  NameCode.pair H (OldInduction.old H i) x

theorem pair (H : HeadData V) {u x : X → Old V} {i : X → Num V}
    (a : Bare.Endpoint.Local.Term H Γ (old ∘ u)) (l : Bare.Endpoint.Local.Term H Γ (nat ∘ i))
    (r : Bare.Endpoint.Local.Term H Γ (old ∘ x)) :
    Bare.Endpoint.Local.Def H Γ (fun z => state H (i z) (x z) = u z) :=
  (R5WFreeze.Safe.pair_old_def (x := OldInduction.old H ∘ i) (y := x) (z := u) a l r).congr
    fun _ => (NameCode.pair_eq (H := H)).symm

theorem exact_rows (H : HeadData V) (b : Old V) (read : Def V (up {nat} old) (fun z => Q z.1 z.2))
    (seen : ∀ i, Window b (Q i)) : ∃ d : Num V → Old V,
    (∀ i y, Mem (part V) y (d i) ↔ Mem (part V) y b ∧ Q i y) ∧ Eval V {nat} old d := by
  let L := fun i (x : Old V) => ∀ y, Mem (part V) y x ↔ Mem (part V) y b ∧ Q i y
  have each (i) : ∃ x, L i x := by
    obtain ⟨s,h⟩ := seen i
    obtain ⟨x,f⟩ := H.model.separate (bel 0 6) (.mem _ _)
      (by simp [bel,Formula.free]) (update (fun _ => b) 6 s) (fun _ _ => False)
    simp (disch := decide) only [bel,Formula.Real,update_self,update_of_ne] at f
    exact ⟨x,fun y => (f y).trans (and_congr_right fun m => h _ m)⟩
  choose d h using each
  have a : Term {nat} (nat (V := V)) := .inl rfl
  have q : Def V (up {nat} old) (fun z => L z.1 z.2) := by
    refine HullTriangle.allOld H ?_
    intro X Γ π m y p
    refine (Def.mem p (m.term (Term.snd _ _))).iff ((Def.mem p (Term.const _)).and ?_)
    apply read.comp (fun z => ((π z).1,y z))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact p
    obtain rfl : j = nat := hj
    exact m.term (a.fst old)
  exact ⟨d,h,q.congr fun z => ⟨fun r => Image.ext H.model fun y => (h z.1 y).trans (r y).symm,
    fun e => (show d z.1 = z.2 from e) ▸ h z.1⟩⟩

theorem state_eval (H : HeadData V) {d : Num V → Old V} (ev : Eval V {nat} old d) :
    Eval V {nat} old (fun i => state H i (d i)) := by
  refine (ev.fst old).bind (olds H) (S := fun z => state H z.1.1 z.2 = z.1.2) ?_
  exact (pair (Γ := up (up {nat} old) old) H (u := fun z => z.1.2) (i := fun z => z.1.1)
    (x := Prod.snd) ((Bare.Endpoint.Local.Term.snd H _ _).fst _)
    (((show Bare.Endpoint.Local.Term H {nat} (nat (V := V)) from .inl rfl).fst old).fst old)
    (Bare.Endpoint.Local.Term.snd H _ _)).forget

section

def Edge (H : HeadData V) (A : Raw (Tests V)) (b : Old V) (d : (Num V × Old V) × Old V → Prop)
    (x y : Old V) := ∃ i j s t, state H i s = x ∧ A.S i = j ∧ state H j t = y ∧
      ∀ z, Mem (part V) z t ↔ Mem (part V) z b ∧ d ((i,z),s)

theorem edge_def (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (b : Old V) {d : (Num V × Old V) × Old V → Prop}
    (p : Bare.Endpoint.Local.Def H (up (up {nat} old) old) d) :
    Bare.Endpoint.Local.Def H (up {old} old) (fun z => Edge H A b d z.1 z.2) := by
  obtain ⟨s,q⟩ := RowMatrix.succ_graph names.frame h
  have f : Bare.Endpoint.Local.Term H {old} (old (V := V)) := .inl rfl
  refine R5WFreeze.Safe.exN H ?_
  intro Y Δ π m i a
  refine R5WFreeze.Safe.exN H ?_
  intro Z Θ ρ l j c
  refine R5WFreeze.Safe.exOld H ?_
  intro W Λ σ k u e
  refine R5WFreeze.Safe.exOld H ?_
  intro B Φ τ o v r
  let t := k.trans o
  let t' := l.trans t
  let w := m.trans t'
  have next : Bare.Endpoint.Local.Def H Φ (fun x => A.S (i (ρ (σ (τ x)))) = j (σ (τ x))) :=
    (Bare.Endpoint.Local.Def.entry (.const H (.old s.property)) (t'.term a) (t.term c)).congr
      fun _ => (q _ _).trans eq_comm
  refine (pair H (u := Prod.fst ∘ π ∘ ρ ∘ σ ∘ τ) (x := u ∘ τ) (i := i ∘ ρ ∘ σ ∘ τ)
    (w.term (f.fst old)) (t'.term a) (o.term e)).and (next.and ?_)
  refine (pair H (u := Prod.snd ∘ π ∘ ρ ∘ σ ∘ τ) (x := v) (i := j ∘ σ ∘ τ)
    (w.term (Bare.Endpoint.Local.Term.snd H _ _)) (t.term c) r).and (R5WFreeze.Safe.allOld H ?_)
  intro L Ψ η z y d₁
  refine (Bare.Endpoint.Local.Def.mem d₁ (z.term r)).iff
    ((Bare.Endpoint.Local.Def.mem d₁ (.const H (.old b.property))).and ?_)
  apply p.comp (fun x => ((i (ρ (σ (τ (η x)))),y x),u (τ (η x))))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨g,hg⟩,rfl⟩⟩,rfl⟩)
  · exact z.term (o.term e)
  · exact d₁
  obtain rfl : g = nat := hg
  exact z.term (t'.term a)
end

theorem orbit (names : BareRun.Named M.toHeadData) (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (read : Def V (up {nat} old) (fun z => Q z.1 z.2)) (seen : ∀ i b, Window b (Q i))
    (step : Stage M.toHeadData (up {nat} old) (Q ∘ Prod.fst) (fun z => Q (A.S z.1) z.2))
    (a : Old V) : ∃ d : Num V → Old V,
    Admissible M.toHeadData (fun i => state M.toHeadData i (d i)) ∧ ∀ i, Reads a (d i) (Q i) := by
  let H := M.toHeadData
  obtain ⟨b,l,m,d,p,k⟩ := step.approx.get names a
  obtain ⟨u,t,ev⟩ := exact_rows H b read (fun i => seen i b)
  have r (i) : Reads b (u i) (Q i) := fun y v => (t _ _).trans (and_iff_right v)
  refine ⟨u,?_,fun i y v => r _ _ (l.tr _ m _ v)⟩
  let f := fun i => state H i (u i)
  have ee : Eval V {nat} old f := state_eval H ev
  obtain ⟨s,q⟩ := R4ReverseRecursion.collect M names (fun i y => f i = y) ee (fun _ => ⟨_,rfl⟩)
  have incl (i) : Mem (part V) (f i) s := by obtain ⟨_,v,rfl⟩ := q i; exact v
  obtain ⟨g,rep⟩ := (R5WFreeze.Safe.square (M := M) (P := Edge H A b d) (edge_def names h b p)).restrict s
  apply of_edges names h ee g
  intro i y
  have upd (z) : Mem (part V) z (u (A.S i)) ↔ Mem (part V) z b ∧ d ((i,z),u i) := by
    refine (t _ _).trans (and_congr_right fun v => (k (i,z) ?_ _ (r i)).symm)
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact v
    obtain rfl : j = nat := hj
    exact l.tr _ l.omega _ (NatPlus.mem H i)
  rw [rep]
  constructor
  · rintro ⟨_,_,j,_,v,w,fst,rfl,rfl,defn⟩
    obtain ⟨num,eq⟩ := NameCode.pair_inj fst
    obtain rfl := OldInduction.old_inj H num
    subst v
    have same : u (A.S j) = w := Image.ext H.model fun z => (upd z).trans (defn z).symm
    exact congrArg (state H _) same
  rintro rfl
  exact ⟨incl _,incl _,i,_,_,_,rfl,rfl,rfl,upd⟩

/-- 一张旧图同时读每个内部时刻。 -/
theorem squares (names : BareRun.Named M.toHeadData) (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (read : Def V (up {nat} old) (fun z => Q z.1 z.2)) (seen : ∀ i b, Window b (Q i))
    (step : Stage M.toHeadData (up {nat} old) (Q ∘ Prod.fst) (fun z => Q (A.S z.1) z.2)) :
    OnSquares M (fun x y => ∃ i, OldInduction.old M.toHeadData i = x ∧ Q i y) := by
  let H := M.toHeadData
  apply of_old
  intro b
  obtain ⟨d,⟨g,_,r⟩,k⟩ := orbit names h read seen step b
  let L := fun x y => ∃ i, OldInduction.old H i = x ∧ ∃ v s, At H g i v ∧ state H i s = v ∧ Mem (part V) y s
  have p : Bare.Endpoint.Local.Def H (up {old} old) (fun z => L z.1 z.2) := by
    have f : Bare.Endpoint.Local.Term H {old} (old (V := V)) := .inl rfl
    refine R5WFreeze.Safe.exN H ?_
    intro Y Δ π m i a
    refine (R5WFreeze.Safe.eq_old_def (x := OldInduction.old H ∘ i) (y := Prod.fst ∘ π) a
      (m.term (f.fst old))).and (R5WFreeze.Safe.exOld H ?_)
    intro Z Θ ρ l v c
    refine R5WFreeze.Safe.exOld H ?_
    intro W Λ σ t s u
    have j := (l.trans t).term a
    exact (R5WFreeze.Safe.at_def H (g := fun _ => g) (j := i ∘ ρ ∘ σ) (r := v ∘ σ)
      (.const H (.old g.property)) j (t.term c)).and
      ((pair H (u := v ∘ σ) (i := i ∘ ρ ∘ σ) (x := s) (t.term c) j u).and
        (Bare.Endpoint.Local.Def.mem ((m.trans (l.trans t)).term (Bare.Endpoint.Local.Term.snd H _ _)) u))
  obtain ⟨z,w⟩ := (R5WFreeze.Safe.square (M := M) (P := L) p).restrict b
  refine ⟨z,fun x y mx my => (w _ _).trans ?_⟩
  rw [and_iff_right mx,and_iff_right my]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨v,s,l,t,m⟩
    have e : d i = s := (NameCode.pair_inj (((r i v).mp l).trans t.symm)).2
    exact (k i _ my).mp (e.symm ▸ m)
  exact fun m => ⟨_,_,(r _ _).mpr rfl,rfl,(k i _ my).mpr m⟩
end R5WEarly
