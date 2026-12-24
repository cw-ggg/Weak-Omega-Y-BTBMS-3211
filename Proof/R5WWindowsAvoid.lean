import R5WWindowsRows

/-! 分歧的旧集极小性若失败，就能同时避开任意有限组外层可读递增列。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5WWindows
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R5WDescent R5WChoose R5WLimits R5WLogic R5WRegister R5WSample
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {n : ℕ} {M : Thin.Model true (n+1) V} {b w a : Old V}

structure Stream (H : HeadData V) where
  seq : Num V → Old V
  read : Eval V {nat} old seq
  inc : letI := numOrder H; ∀ i j, i ≤ j → Sub (seq i) (seq j)

def Repeats (b w a : Old V) := (∃ s, Mem (part V) s a) ∧
  ∀ s, Mem (part V) s a → ∃ u, Mem (part V) u a ∧ Split b w u s

def Removed (b w a x : Old V) := ∃ s u, Mem (part V) s a ∧ Mem (part V) u a ∧
    Split b w u s ∧ Mem (part V) x s ∧ ¬ Mem (part V) x u

theorem removed_test (H : HeadData V) (b w a : Old V) : Def V {old} (Removed b w a) := by
  apply Bare.Endpoint.Local.Def.forget (H := H)
  have i : Bare.Endpoint.Local.Term H {old} (old (V := V)) := .inl rfl
  refine R5WFreeze.Safe.exOld H ?_
  intro X Γ π m s p
  refine R5WFreeze.Safe.exOld H ?_
  intro Y Δ ρ l u r
  have v := (m.trans l).term i
  refine (Bare.Endpoint.Local.Def.mem (l.term p) (.const H (.old a.property))).and
    ((Bare.Endpoint.Local.Def.mem r (.const H (.old a.property))).and (Bare.Endpoint.Local.Def.and ?_
      ((Bare.Endpoint.Local.Def.mem v (l.term p)).and (Bare.Endpoint.Local.Def.mem v r).neg)))
  apply (split_test H b w).comp (fun z => (u z,s (ρ z)))
  rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
  · exact l.term p
  obtain rfl : j = old := hj
  exact r

theorem avoid_one (d : Stream H) (bad : Repeats b w a) :
    ∃ c, Sub c a ∧ Repeats b w c ∧ ∀ j, ¬Removed b w c (d.seq j) := by
  letI := numOrder H
  by_cases hit : ∃ i, Removed b w a (d.seq i)
  swap
  · exact ⟨a,fun _ h => h,bad,fun j r => hit ⟨j,r⟩⟩
  have p := removed_test H b w a
  have e : Def V {nat} (fun i => Removed b w a (d.seq i)) :=
    d.read.bind (olds H) (S := fun z => Removed b w a z.2)
      (p.comp Prod.snd (by rintro _ rfl;exact Term.snd _ _))
  obtain ⟨i,⟨s,u,_,mu,⟨_,y,_,_,k⟩,ms,no⟩,least⟩ := leastNum H e hit
  have test := sub_test (H := H) (s := id) (u := fun _ => u) (Γ := {old (V := V)})
    (.inl rfl) (.const H (.old u.property))
  obtain ⟨t,m⟩ := R5WFreeze.Safe.slice test a
  obtain ⟨c,r⟩ := H.model.separate (bel 0 6) (.mem _ _)
    (by simp [bel,Formula.free]) (update (fun _ => a) 6 t) (fun _ _ => False)
  simp (disch := decide) only [bel,Formula.Real,update_self,update_of_ne] at r
  have eq (x) : Mem (part V) x c ↔ Mem (part V) x a ∧ Sub x u :=
    (r x).trans (and_congr_right (m x))
  have sub : Sub c a := fun x h => ((eq _).mp h).1
  refine ⟨c,sub,⟨⟨u,(eq _).mpr ⟨mu,fun _ h => h⟩⟩,?_⟩,?_⟩
  · intro x l
    obtain ⟨z,mz,q⟩ := bad.2 x (sub x l)
    obtain ⟨_,_,_,_,spec⟩ := show Split b w z x from q
    exact ⟨z,(eq _).mpr ⟨mz,fun v mv => ((eq _).mp l).2 _ ((spec v).mp mv).1⟩,q⟩
  rintro j ⟨x,z,l,mz,p,mx,nz⟩
  have le : i ≤ j := le_of_not_gt fun lt => least _ lt ⟨x,z,sub _ l,sub _ mz,p,mx,nz⟩
  exact no ((k _).mpr ⟨ms,fun my => ((k _).mp (((eq x).mp l).2 _ mx)).2 (d.inc _ _ le _ my)⟩)

/-- 对每一份标准有限表，仍然保留同一个旧反例中非空、可继续删减的子集。 -/
theorem avoid (ds : List (Stream H)) (bad : Repeats b w a) :
    ∃ c, Sub c a ∧ Repeats b w c ∧ ∀ d ∈ ds, ∀ j, ¬Removed b w c (d.seq j) := by
  induction ds generalizing a with
  | nil => exact ⟨a,fun _ m => m,bad,by simp⟩
  | cons d ds ih =>
    obtain ⟨u,l,k,h⟩ := avoid_one d bad
    obtain ⟨c,m,r,t⟩ := ih k
    refine ⟨c,fun _ a => l _ (m _ a),r,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|e
    · rintro i ⟨s,z,x,y,v,a,f⟩
      exact h i ⟨_,_,m _ x,m _ y,v,a,f⟩
    exact t p e

def Rising (z : Old V) := (∃ x, Mem (part V) x z) ∧
  ∀ x, Mem (part V) x z → ∃ v, Mem (part V) v z ∧ Grow v x

theorem obstruction (fail : ¬ MinimalOnSets (Split b w)) (ds : List (Stream H)) :
    ∃ z, Sub z w ∧ Rising z ∧ ∀ d ∈ ds, ∀ i, ¬ Mem (part V) (d.seq i) z := by
  unfold MinimalOnSets at fail
  push Not at fail
  obtain ⟨a,ne,step⟩ := fail
  obtain ⟨c,_,⟨⟨s,ms⟩,next⟩,out⟩ := avoid ds (b := b) (w := w) (a := a) ⟨ne,step⟩
  obtain ⟨u,mu,q⟩ := next _ ms
  obtain ⟨sub,_,_,⟨⟨z,l,h⟩,_⟩,k⟩ := show Split b w u s from q
  exact ⟨z,fun _ m => sub _ (h _ m).1,⟨l,fun _ m => (h _ m).2.2⟩,fun d e i m =>
    out d e i ⟨s,u,ms,mu,q,(h _ m).1,fun f => ((k _).mp f).2 (h _ m).2.1⟩⟩
end R5WWindows
