import R5WWindowsAvoid

/-! 模型自然数范围内的列族，包含非标准有限的情况。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5WWindows
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R5WDescent R5WChoose R5WLimits R5WLogic R5WRegister R5WSample
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {A : Raw (Tests V)} {b w a : Old V}

structure Batch (H : HeadData V) where
  row : Num V → Stream H
  read : Eval V (up {nat} nat) old (fun z => (row z.1).seq z.2)
  size : Num V

theorem split_read (H : HeadData V) (b w : Old V) {u s : X → Old V}
    (p : Term Γ (old ∘ u)) (q : Term Γ (old ∘ s)) :
    Def V Γ (fun z => Split b w (u z) (s z)) := by
  apply (split_test H b w).forget.comp (fun z => (u z,s z))
  rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
  · exact q
  obtain rfl : j = old := hj
  exact p

theorem rep_read (H : HeadData V) (b w : Old V) {c : X → Old V} (p : Term Γ (old ∘ c)) :
    Def V Γ (fun z => Repeats b w (c z)) := by
  refine (HullTriangle.exOld H ?_).and (HullTriangle.allOld H ?_)
  · intro Y Δ π m x l
    exact Def.mem l (m.term p)
  intro Y Δ π m s l
  refine (Def.mem l (m.term p)).imp (HullTriangle.exOld H ?_)
  intro Z Θ ρ r u k
  exact (Def.mem k ((m.trans r).term p)).and
    (split_read H b w (u := u) (s := s ∘ ρ) k (r.term l))

theorem removed_read (H : HeadData V) (b w : Old V) {c x : X → Old V}
    (p : Term Γ (old ∘ c)) (q : Term Γ (old ∘ x)) : Def V Γ (fun z => Removed b w (c z) (x z)) := by
  refine HullTriangle.exOld H ?_
  intro Y Δ π m s l
  refine HullTriangle.exOld H ?_
  intro Z Θ ρ r u k
  have v := (m.trans r).term q
  have g := (m.trans r).term p
  exact (Def.mem (r.term l) g).and ((Def.mem k g).and
    ((split_read H b w (u := u) (s := s ∘ ρ) k (r.term l)).and
      ((Def.mem v (r.term l)).and (Def.mem v k).neg)))

def Avoids (b w a : Old V) (D : Batch H) (k : Num V) :=
  letI := numOrder H
  ∃ c, Sub c a ∧ Repeats b w c ∧ ∀ i, i < k → ∀ j, ¬Removed b w c ((D.row i).seq j)

theorem avoids_test (b w a : Old V) (D : Batch H) : Def V {nat} (Avoids b w a D) := by
  letI := numOrder H
  have t : Term {nat} (nat (V := V)) := .inl rfl
  refine HullTriangle.exOld H ?_
  intro X Γ π m c p
  refine (HullTriangle.allOld H ?_).and ((rep_read H b w (c := c) p).and ?_)
  · intro Y Δ ρ r x l
    exact (Def.mem l (r.term p)).imp (Def.mem l (.const _))
  let Δ := up Γ (nat (V := V))
  let Θ := up Δ (nat (V := V))
  have e : Eval V Θ old (fun z => (D.row z.1.2).seq z.2) := by
    apply D.read.comp (fun z : (X × Num V) × Num V => (z.1.2,z.2))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact Term.snd _ _
    obtain rfl : j = nat := hj
    exact (Term.snd _ _).fst _
  have z := e.bind (olds H) (S := fun z => Removed b w (c z.1.1.1) z.2)
    (removed_read H b w (c := fun z : ((X × Num V) × Num V) × Old V => c z.1.1.1) (x := Prod.snd)
      (((p.fst nat).fst nat).fst old) (Term.snd _ _))
  exact ((Def.mem (Term.snd _ _) ((m.term t).fst nat)).imp (z.neg.all (numbers H))).all (numbers H)

theorem avoid_internal (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (D : Batch H) (bad : Repeats b w a) : ∀ k, Avoids b w a D k := by
  letI := numOrder H
  apply names.frame.induction _ ((avoids_test b w a D).reals H)
  intro k ih
  rcases h.pred k with rfl|⟨j,rfl⟩
  · exact ⟨a,fun _ m => m,bad,fun i l => (h.zero i ((h.agree _ _).mpr l)).elim⟩
  obtain ⟨u,s,t,v⟩ := ih j ((h.agree _ _).mpr (h.step j))
  obtain ⟨c,m,r,p⟩ := avoid_one (D.row j) t
  refine ⟨c,fun _ f => s _ (m _ f),r,fun i l => ?_⟩
  rcases ((h.lt_succ _ _).mp l).eq_or_lt with rfl|lt
  · exact p
  rintro o ⟨x,y,l,k,q,z,f⟩
  exact v i lt o ⟨_,_,m _ l,m _ k,q,z,f⟩

def Batch.hits (D : Batch H) (z : Old V) :=
  letI := numOrder H
  ∃ i, i < D.size ∧ ∃ j, Mem (part V) ((D.row i).seq j) z

theorem obstruction_internal (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (fail : ¬ MinimalOnSets (Split b w)) (D : Batch H) :
    ∃ z, Sub z w ∧ Rising z ∧ ¬ D.hits z := by
  unfold MinimalOnSets at fail
  push Not at fail
  obtain ⟨a,ne,step⟩ := fail
  obtain ⟨c,_,⟨⟨s,ms⟩,next⟩,out⟩ := avoid_internal names h D (b := b) (w := w) (a := a) ⟨ne,step⟩ D.size
  obtain ⟨u,mu,q⟩ := next _ ms
  obtain ⟨sub,_,_,⟨⟨z,l,f⟩,_⟩,k⟩ := show Split b w u s from q
  exact ⟨z,fun _ m => sub _ (f _ m).1,⟨l,fun _ m => (f _ m).2.2⟩,fun ⟨i,e,j,m⟩ =>
    out i e j ⟨s,u,ms,mu,q,(f _ m).1,fun r => ((k _).mp r).2 (f _ m).2.1⟩⟩
end R5WWindows
