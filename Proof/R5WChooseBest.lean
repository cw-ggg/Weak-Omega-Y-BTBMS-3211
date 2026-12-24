import R5WChooseOld

/-! Pointwise minimization, with a uniform bounded readout. -/
set_option autoImplicit false
namespace R5WChoose
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder E] {C : Events V E} [LinearOrder K]
  {T : E → Fibre H K S} {β : E → Label H} {A : Raw (Tests V)}
variable {ex : Bool} {i : ℕ}

def Opt (p : Ranking H) (P : Old V → Prop) (y : Old V) :=
  P y ∧ ∀ z, P z → p.rank y ≤ p.rank z

theorem opt_unique (p : Ranking H) {P : Old V → Prop} (small : Def V {old} P) (q : ∃ x, P x) :
    ∃! x, Opt p P x := by
  obtain ⟨x,a,b⟩ := minimum p small q
  exact ⟨x,⟨a,b⟩,fun y h => p.injective (le_antisymm (h.2 x a) (b y h.1))⟩

theorem opt_def (p : Ranking H) {P : X → Old V → Prop} {y : X → Old V}
    (u : Term Γ (old ∘ y)) (w : Def V (up Γ old) (fun z => P z.1 z.2)) :
    Def V Γ (fun z => Opt p (P z) (y z)) := by
  refine Def.and ?_ ((w.imp (p.compare (x := y ∘ Prod.fst) (y := Prod.snd) (u.fst old)
    (Term.snd _ _))).all (olds H))
  apply w.comp (fun z => (z,y z))
  rintro _ (rfl|⟨j,rfl⟩)
  · exact u
  exact .inl j.property

section
variable [LinearOrder (Num V)] [OrderBot (Num V)] (D : Tails (Num V) (Old V))

def BelowBad (B : Fibre H K S) (a : Label H) (x y : Old V) :=
  B.bad D a y ∧ B.key y < B.key x

def greedy (p : Ranking H) (B : Fibre H K S) (a : Label H) : Rule V :=
  ⟨Opt p (B.bad D a),fun x => Opt p (BelowBad D B a x)⟩

def Occurs (p : Ranking H) (A : Raw (Tests V)) (B : Fibre H K S) (a : Label H) (y : Old V) :=
  ∃ n, (greedy D p B a).Reach H A n y

end

namespace Sheet
variable (w : Sheet C T β)
include w in
theorem low (h : letI := numOrder H; KeyDecode.Numbers A) (p : Ranking H)
    {e : X → E} (t : Term Γ (C.code ∘ e)) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
      Rule.Low Γ (fun z => greedy D p (T (e z)) (β (e z))) := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  constructor
  · refine opt_def p (P := fun z : X × Old V => (T (e z.1)).bad D (β (e z.1)))
      (y := Prod.snd) (Term.snd _ _) ?_
    exact w.bad h (e := fun z : (X × Old V) × Old V => e z.1.1) (x := Prod.snd)
      ((t.fst old).fst old) (Term.snd _ _) D adm
  refine opt_def p (P := fun z : (X × Old V) × Old V => BelowBad D (T (e z.1.1))
    (β (e z.1.1)) z.1.2) (y := Prod.snd) (Term.snd _ _) ?_
  let f := fun z : ((X × Old V) × Old V) × Old V => e z.1.1.1
  have s := ((t.fst (old (V := V))).fst (old (V := V))).fst (old (V := V))
  exact (w.bad h (e := f) (x := Prod.snd) s (Term.snd _ _) D adm).and
    (w.lt (e := f) (x := Prod.snd) (y := fun z => z.1.1.2) s (Term.snd _ _)
      (((Term.snd Γ old).fst old).fst old))

include w in
theorem column (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (p : Ranking H) (e : E) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
    (∃ v, (T e).candidate D (β e) v) → ∃ d : Num V → Old V, Eval V {nat} old d ∧
      (∀ n y, (greedy D p (T e) (β e)).Reach H A n y ↔ d n = y) ∧
      (∀ n, (T e).bad D (β e) (d n)) ∧ StrictAnti ((T e).key ∘ d) ∧
      (∀ n, Opt p (BelowBad D (T e) (β e) (d n)) (d (A.S n))) ∧
      (Admissible H d → Best (T e) D p.rank (β e) d) := by
  letI := numOrder H
  letI := numBot (H := H) h
  rintro D adm ⟨v,cand⟩
  let R := greedy D p (T e) (β e)
  have small {Y : Type} {Δ : Set (Y → U)} {j : Y → Num V} {z : Y → Old V}
      (u : Term Δ (nat ∘ j)) (b : Term Δ (old ∘ z)) :
      Def V Δ (fun x => R.Reach H A (j x) (z x)) :=
    Rule.low (w.low h p (e := fun _ => e) (Term.const _) D adm) names h (i := j) (y := z) u b
  have bad := w.bad h (Γ := {old}) (e := fun _ => e) (x := id) (Term.const _) (.inl rfl) D adm
  have valid (i x) (r : R.Reach H A i x) : (T e).bad D (β e) x := by
    obtain ⟨_,q,b⟩ := r
    rcases h.pred i with rfl|⟨j,rfl⟩
    · exact ((q _ _ b).1 rfl).1
    obtain ⟨_,_,step⟩ := (q _ _ b).2 _ rfl
    exact step.1.1
  have start : ∃! x, R.root x := opt_unique p bad ⟨_,v,cand,rfl⟩
  have move (i x) (r : R.Reach H A i x) : ∃! y, R.step x y := by
    apply opt_unique p (P := BelowBad D (T e) (β e) x)
    · exact bad.and (w.lt (e := fun _ => e) (x := id) (y := fun _ => x)
        (Term.const _) (.inl rfl) (Term.const _))
    obtain ⟨z,ok,rfl⟩ := valid i x r
    let k := A.S ⊥
    refine ⟨z k,⟨z ∘ D.shift k,⟨D.closed ok.1 _,fun _ => ok.2.1 _,
      ok.2.2.comp_strictMono (D.mono k)⟩,congrArg z (D.first k)⟩,ok.2.2 (h.step _)⟩
  obtain ⟨d,read,eq,root,next⟩ := R.run names h @small start move
  have bd (i) := valid i (d i) ((eq i _).mpr rfl)
  have strict : StrictAnti ((T e).key ∘ d) := by
    have s := strictThrough names h (R := fun i j => (T e).key (d j) < (T e).key (d i))
      (fun i => Eval.bind read (olds H) (S := fun z => (T e).key z.2 < (T e).key (d i))
        (w.lt (e := fun _ => e) (x := Prod.snd) (y := fun _ => d i) (Term.const _)
          (Term.snd _ _) (Term.const _))) (fun j => (next j).1.2)
      (fun _ _ _ a b => b.trans a)
    exact fun {_ _} l => s _ _ l
  refine ⟨d,read,eq,bd,strict,next,fun ad => ⟨⟨by rw [adm]; exact ad,?_,strict⟩,?_⟩⟩
  · intro n
    obtain ⟨z,q,a⟩ := bd n
    rw [← a]; exact q.2.1 _
  intro n x b lower
  rcases h.pred n with rfl|⟨j,rfl⟩
  · exact root.2 x b
  exact (next j).2 _ ⟨b,lower j (h.step j)⟩

include w in
theorem bit (h : letI := numOrder H; KeyDecode.Numbers A) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
      Def V {C.code} (fun e => ∃ v, (T e).candidate D (β e) v) := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  have u : Term {C.code} C.code := .inl rfl
  apply ((w.bad h (e := Prod.fst) (x := Prod.snd) (u.fst old) (Term.snd _ _) D adm).ex (olds H)).congr
  exact fun _ => ⟨fun ⟨_,v,a,_⟩ => ⟨v,a⟩,fun ⟨v,a⟩ => ⟨_,v,a,rfl⟩⟩

include w in
/-- Pointwise least extendible choices at every event. An empty pool
produces a constant row. Even without compression each query is bounded. -/
theorem schedule (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (p : Ranking H) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
    ∃ d, Readable C d ∧ ∀ e, (∃ v, (T e).candidate D (β e) v) →
      (∀ n y, (greedy D p (T e) (β e)).Reach H A n y ↔ d e n = y) ∧
      StrictAnti ((T e).key ∘ (d e)) ∧
      (∀ n, Opt p (BelowBad D (T e) (β e) (d e n)) (d e (A.S n))) ∧
      (Admissible H (d e) → Best (T e) D p.rank (β e) (d e)) := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  let ok := fun e => ∃ v, (T e).candidate D (β e) v
  let blank := NatPlus.wObj H
  let P := fun e n y => (ok e ∧ (greedy D p (T e) (β e)).Reach H A n y) ∨ (¬ok e ∧ blank = y)
  have total (e) : ∃ d : Num V → Old V, (∀ n y, P e n y ↔ d n = y) ∧ (ok e →
      (∀ n y, (greedy D p (T e) (β e)).Reach H A n y ↔ d n = y) ∧
      StrictAnti ((T e).key ∘ d) ∧
      (∀ n, Opt p (BelowBad D (T e) (β e) (d n)) (d (A.S n))) ∧
      (Admissible H d → Best (T e) D p.rank (β e) d)) := by
    by_cases b : ok e
    · obtain ⟨d,_,q,_,l,k,v⟩ := w.column names h p e D adm b
      exact ⟨d,fun n y => by simp only [P,b,q,true_and,not_true,false_and,or_false],
        fun _ => ⟨q,l,k,v⟩⟩
    exact ⟨fun _ => blank,fun n y => by simp [P,b],fun e => (b e).elim⟩
  choose d graph law using total
  refine ⟨d,?_,law⟩
  have t : Term {C.code} C.code := .inl rfl
  have r := w.low h p (e := fun z : (E × Num V) × Old V => z.1.1)
    ((t.fst nat).fst old) D adm
  have q := Rule.low r names h (i := fun z => z.1.2) (y := Prod.snd)
    ((Term.snd _ _).fst _) (Term.snd _ _)
  have b := ((w.bit h D adm).fst (nat (V := V))).fst (old (V := V))
  exact ((b.and q).or (b.neg.and (eq_old_def (x := fun _ => blank) (y := Prod.snd)
    (Term.const _) (Term.snd _ _)))).congr fun _ => graph _ _ _

theorem select (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    {T : E → Fibre M.toHeadData K S} {β : E → Label M.toHeadData} (w : Sheet C T β)
    (p : Ranking M.toHeadData) (l : OnSquares M (fun x y => p.rank x ≤ p.rank y)) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible M.toHeadData →
    (∀ e, (∃ v, (T e).candidate D (β e) v) → OnSquares M (BelowBad D (T e) (β e))) →
    ∃ d, Readable C d ∧ ∀ e, (∃ v, (T e).candidate D (β e) v) →
      Best (T e) D p.rank (β e) (d e) ∧ ∀ n, Occurs D p A (T e) (β e) (d e n) := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  intro D adm localAt
  obtain ⟨d,read,q⟩ := w.schedule names h p D adm
  refine ⟨d,read,fun e b => ?_⟩
  obtain ⟨f,_,s,k⟩ := q e b
  have u : Eval V {nat} old (d e) := read.read (g := fun _ => e) (n := id) (Term.const _) (.inl rfl)
  exact ⟨k (compress names h p (localAt e b) l u s),fun n => ⟨n,(f n _).mpr rfl⟩⟩
end Sheet

#print axioms Sheet.column
#print axioms Sheet.schedule
#print axioms Sheet.select
end R5WChoose
