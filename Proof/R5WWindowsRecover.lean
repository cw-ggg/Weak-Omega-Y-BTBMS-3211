import R5WWindowsSplit

set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5WWindows
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef R5WChoose R5WLogic R5WRegister R5WSample
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {n : ℕ} {M : Thin.Model true (n+1) V} {d : Num V → Old V}

/-- 一族外层可读、可严格延长的真实记录迫使旧部也有可严格延长的非空子族。 -/
theorem live (names : BareRun.Named M.toHeadData) (s : Old V)
    {P : Old V → Prop} (q : Bare.Endpoint.Local.Def M.toHeadData {old} P)
    {A : Old V → Prop} (test : Def V {old} A) (ne : ∃ x, A x)
    (ok : ∀ x, A x → Mem (part V) x s ∧ P x)
    (step : ∀ x, A x → ∃ v, A v ∧ Grow v x) : Live s P := by
  let H := M.toHeadData
  let R := fun v x => (Mem (part V) x s ∧ P x) ∧ Grow v x
  have r : Bare.Endpoint.Local.Def H (up {old} old) (fun z => R z.1 z.2) := by
    have a : Bare.Endpoint.Local.Term H {old} (old (V := V)) := .inl rfl
    have b := Bare.Endpoint.Local.Term.snd H {old (V := V)} (old (V := V))
    exact ((Bare.Endpoint.Local.Def.mem b (.const H (.old s.property))).and
      (q.comp Prod.snd (by rintro _ rfl;exact b))).and
      (grow_test (s := Prod.fst) (u := Prod.snd) (a.fst old) b)
  by_contra fail
  have wf : MinimalOnSets R := by
    intro z a
    by_contra no
    push Not at no
    refine fail ⟨z,a,fun x m => ?_⟩
    obtain ⟨v,l,⟨k,u⟩,e⟩ := no x m
    exact ⟨k,u,v,l,e⟩
  obtain ⟨x,a,f⟩ := low_min names (R := R) r.forget (R5WFreeze.Safe.square r) wf test ne
  obtain ⟨v,m,g⟩ := step x a
  exact f v m ⟨ok x a,g⟩

def Often (H : HeadData V) (d : Num V → Old V) (s : Old V) :=
  letI := numOrder H
  ∀ i, ∃ j, i ≤ j ∧ Mem (part V) (d j) s

theorem often_test (H : HeadData V) (read : Eval V {nat} old d) :
    Def V {old} (Often H d) := by
  letI := numOrder H
  have a : Term {old} (old (V := V)) := .inl rfl
  let Γ := up (up {old (V := V)} (nat (V := V))) (nat (V := V))
  have v : Eval V Γ old (fun z => d z.2) := read.comp Prod.snd (by rintro _ rfl;exact Term.snd _ _)
  have l : Def V Γ (fun z => z.1.2 ≤ z.2) :=
    (Def.mem (V := V) (Term.snd _ _) ((Term.snd _ _).fst _)).neg.congr fun z => show ¬ z.2 < z.1.2 ↔ z.1.2 ≤ z.2 from not_lt
  exact ((l.and (v.bind (olds H) (S := fun z => Mem (part V) z.2 z.1.1.1)
    (Def.mem (Term.snd _ _) (((a.fst nat).fst nat).fst old)))).ex (numbers H)).all (numbers H)

theorem tail_live (names : BareRun.Named M.toHeadData) (read : Eval V {nat} old d)
    (s : Old V) (often : Often M.toHeadData d s)
    (strict : letI := numOrder M.toHeadData; ∀ i, ∃ j, ∀ k, j ≤ k → Grow (d k) (d i))
    {P : Old V → Prop} (q : Bare.Endpoint.Local.Def M.toHeadData {old} P)
    (tail : letI := numOrder M.toHeadData; ∃ i, ∀ j, i ≤ j → P (d j)) : Live s P := by
  let H := M.toHeadData
  letI := numOrder H
  obtain ⟨i,t⟩ := tail
  let A := fun x => Mem (part V) x s ∧ ∃ j, i ≤ j ∧ d j = x
  have a : Def V {old} A := by
    have v : Term {old} (old (V := V)) := .inl rfl
    refine (Def.mem v (Term.const _)).and (Def.ex (S := fun z : Old V × Num V => i ≤ z.2 ∧ d z.2 = z.1) ?_ (numbers H))
    refine (Def.congr (Def.mem (Term.snd _ _) (Term.const i.val)).neg (fun z => show ¬ z.2 < i ↔ i ≤ z.2 from not_lt)).and ?_
    apply Def.comp read Prod.swap
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact v.fst _
    obtain rfl : j = nat := hj
    exact Term.snd _ _
  obtain ⟨j,l,m⟩ := often i
  refine live names s q a ⟨_,m,j,l,rfl⟩ ?_ ?_
  · rintro _ ⟨h,u,o,rfl⟩
    exact ⟨h,t u o⟩
  rintro _ ⟨_,u,_,rfl⟩
  obtain ⟨v,e⟩ := strict u
  obtain ⟨k,p,h⟩ := often (max v i)
  exact ⟨_,⟨h,k,(max_le_iff.mp p).2,rfl⟩,e k (max_le_iff.mp p).1⟩

theorem minimal (names : BareRun.Named M.toHeadData) (read : Eval V {nat} old d)
    (b w : Old V) (often : Often M.toHeadData d w) (wf : MinimalOnSets (Split b w)) :
    ∃ s, Often M.toHeadData d s ∧ ∀ y, Mem (part V) y b → Fork s y →
      letI := numOrder M.toHeadData; ¬∃ i, ∀ j, i ≤ j → ¬Mem (part V) y (d j) := by
  let H := M.toHeadData
  letI := numOrder H
  have p := split_test H b w
  have a := (sub_test (s := id) (u := fun _ => w) (H := H) (Γ := {old (V := V)})
    (.inl rfl) (.const H (.old w.property))).forget.and (often_test H read)
  obtain ⟨s,⟨sub,hit⟩,f⟩ := low_min names (R := Split b w) p.forget
    (R5WFreeze.Safe.square p) wf a ⟨w,fun _ h => h,often⟩
  refine ⟨s,hit,?_⟩
  rintro y m fork ⟨i,t⟩
  obtain ⟨u,e⟩ := H.model.separate (.neg (bel 6 0)) (.neg (.mem _ _))
    (by simp [bel,Formula.free]) (update (fun _ => s) 6 y) (fun _ _ => False)
  simp (disch := decide) only [bel,Formula.Real,update_self,update_of_ne] at e
  refine f u ⟨fun x l => sub _ ((e _).mp l).1,?_⟩ ⟨sub,y,m,fork,e⟩
  intro j
  obtain ⟨k,l,r⟩ := hit (max i j)
  exact ⟨k,(max_le_iff.mp l).2,(e _).mpr ⟨r,t k (max_le_iff.mp l).1⟩⟩

/-- 上界族只需命中任意晚的落选集，允许相反读数各自保有严格增长的旧子族。 -/
theorem recover (names : BareRun.Named M.toHeadData) (read : Eval V {nat} old d)
    (mono : letI := numOrder M.toHeadData; ∀ i j, i ≤ j → Sub (d i) (d j))
    (b w : Old V) (often : Often M.toHeadData d w) (wf : MinimalOnSets (Split b w)) :
    Window b (fun y => ¬∃ i, Mem (part V) y (d i)) := by
  let H := M.toHeadData
  letI := numOrder H
  by_cases stop : ∃ i, ∀ j, Sub (d j) (d i)
  · obtain ⟨i,p⟩ := stop
    obtain ⟨s,f⟩ := H.model.separate (.neg (bel 0 6)) (.neg (.mem _ _))
      (by simp [bel,Formula.free]) (update (fun _ => b) 6 (d i)) (fun _ _ => False)
    simp (disch := decide) only [bel,Formula.Real,update_self,update_of_ne] at f
    exact ⟨s,fun y m => (f y).trans ((and_iff_right m).trans (not_congr
      ⟨fun a => ⟨i,a⟩,fun ⟨j,a⟩ => p j y a⟩))⟩
  push Not at stop
  have strict (i) : ∃ j, ∀ k, j ≤ k → Grow (d k) (d i) := by
    obtain ⟨j,h⟩ := stop i
    exact ⟨max i j,fun k l => ⟨mono _ _ (max_le_iff.mp l).1,
      fun q => h fun x a => q _ (mono j k (max_le_iff.mp l).2 x a)⟩⟩
  obtain ⟨s,o,avoid⟩ := minimal names read b w often wf
  have a : Bare.Endpoint.Local.Term H {old} (old (V := V)) := .inl rfl
  have test := live_test (s := fun _ => s) (y := id) (.const H (.old s.property)) a id (fun r => r)
  obtain ⟨u,e⟩ := R5WFreeze.Safe.slice test.neg b
  refine ⟨u,fun y m => (e y m).trans (not_congr ?_)⟩
  have p : Bare.Endpoint.Local.Def H {old} (fun x => Mem (part V) y x) :=
    Bare.Endpoint.Local.Def.mem (.const H (.old y.property)) a
  constructor
  · intro yes
    by_contra no
    obtain ⟨i,_,_⟩ := o (R5WRegister.num H 0)
    have tail : ∃ i, ∀ j, i ≤ j → ¬ Mem (part V) y (d j) := ⟨i,fun j _ h => no ⟨j,h⟩⟩
    exact avoid y m ⟨yes,tail_live names read s o strict p.neg tail⟩ tail
  rintro ⟨i,h⟩
  exact tail_live names read s o strict p ⟨i,fun j l => mono i j l y h⟩
end R5WWindows
