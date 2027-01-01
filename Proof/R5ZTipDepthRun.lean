import R5ZTipDepthLift

namespace R5ZTipDepth
open R5ZTipStruct R5Z.Cantor.Queries
set_option maxHeartbeats 1800000
variable {X Y : Type} {A : LiftRun X} {D : LiftRun Y} {H : X → Prop}

structure Machine (X Y : Type) where
  src : Codec X
  dst : Codec Y
  read : X → Option (List (Tree X))
  write : List (Tree Y) → Option Y
  fuel : X → List (Tree X) → ℕ

variable (A D) (P : Machine X Y)

def resolve (f : X → Option Y) (x : X) := (P.read x).bind fun l =>
  (resolveTrees P.src P.dst ⟨A.site.c.changeSmall D.site.c,f⟩ x (P.fuel x l) l).bind
    fun r => P.write r.2

def step (f : X → Option Y) := A.step D (resolve A D P f) f

def run : ℕ → X → Option Y :=
  Nat.rec (motive := fun _ => X → Option Y) (fun _ => none) (fun _ => step A D P)

def inner (x : X) : List X :=
  match P.read x with
  | none => []
  | some l => l.flatMap (scan P.src (fresh (P.src.headLeaves x)) (P.fuel x l)).tree

def children (x : X) : List X :=
  if A.stable x then inner P x else
    match A.raise x with
    | none => []
    | some (b,w) => upper A b w

variable {A D P} {f g : X → Option Y} {x : X}

theorem stable (t : A.stable x = true) : children A P x = inner P x := by
  rw [children,if_pos t]

theorem raised (t : A.stable x = false) {b w} (r : A.raise x = some (b,w)) :
    children A P x = upper A b w := by simp [children,t,r]

theorem resolve_eq (e : Agree f g (inner P x)) : resolve A D P f x = resolve A D P g x := by
  unfold resolve
  cases r : P.read x with
  | none => rfl
  | some l =>
    rw [inner,r] at e
    simp only [Option.bind_some,resolveTrees]
    rw [(trace P.src P.dst _ f g _ _ l).same e]

theorem step_eq (e : Agree f g (children A P x)) :
    step A D P f x = step A D P g x := by
  unfold step LiftRun.step
  cases t : A.stable x with
  | true =>
    rw [stable t] at e
    rw [resolve_eq e,if_pos rfl,if_pos rfl]
  | false =>
    simp only [Bool.false_eq_true,if_false]
    cases r : A.raise x with
    | none => rfl
    | some p =>
      obtain ⟨b,w⟩ := p
      rw [raised t r] at e
      exact act_same e

theorem stable_log (t : A.stable x = true) {y : Y} (e : step A D P f x = some y) :
    ∃ l log out, P.read x = some l ∧
      resolveTrees P.src P.dst ⟨A.site.c.changeSmall D.site.c,f⟩ x (P.fuel x l) l = some (log,out) ∧
      P.write out = some y ∧ D.stable y = true ∧ log.map Prod.fst = children A P x ∧
      ∀ p ∈ log, f p.1 = some p.2 := by
  rw [step,LiftRun.step,if_pos t,Option.filter_eq_some_iff] at e
  obtain ⟨h,k⟩ := e
  obtain ⟨l,r,u⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨log,out⟩,a,b⟩ := Option.bind_eq_some_iff.mp u
  refine ⟨l,log,out,r,a,b,k,?_⟩
  rw [stable t,inner,r]
  exact (trace P.src P.dst (A.site.c.changeSmall D.site.c) f f _ _ l).log _ _ a

theorem step_domain {y : Y} (e : step A D P f x = some y) :
    ∀ d ∈ children A P x, ∃ z, f d = some z := by
  cases t : A.stable x with
  | true =>
    obtain ⟨_,_,_,_,_,_,_,l,h⟩ := stable_log t e
    rw [← l]
    intro d m
    obtain ⟨p,i,rfl⟩ := List.mem_map.mp m
    exact ⟨_,h _ i⟩
  | false =>
    simp only [step,LiftRun.step,t,Bool.false_eq_true,if_false] at e
    obtain ⟨⟨b,w⟩,r,a⟩ := Option.bind_eq_some_iff.mp e
    rw [raised t r]
    exact (act_data a).2

/-- 只对实际读出的稳定森林要求入口是本侧许可实头。 -/
structure Closed (A : LiftRun X) (D : LiftRun Y) (P : Machine X Y) (H : X → Prop)
    : Prop extends Lift A D H where
  valid : ∀ x, H x → A.stable x = true → ∀ h ∈ inner P x, H h

variable (q : Closed A D P H)
include q

theorem smaller (v : H x) (t : A.stable x = false) {h : X} (m : h ∈ children A P x) :
    H h ∧ A.budget h < A.budget x := by
  obtain ⟨b,w,r⟩ := q.drop.raise x v t
  rw [raised t r] at m
  exact q.drop.drop x v t b w r h ((q.toLift.mem v t r h).mp m)

theorem valid (v : H x) {h : X} (m : h ∈ children A P x) : H h := by
  cases t : A.stable x with
  | false => exact (smaller q v t m).1
  | true => rw [stable t] at m;exact q.valid x v t _ m

omit q in
theorem grow {n r : ℕ} (le : n ≤ r) {y : Y} (e : run A D P n x = some y) :
    run A D P r x = some y := by
  induction n generalizing r x y with
  | zero => contradiction
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      change step A D P (run A D P n) x = _ at e
      change step A D P (run A D P r) x = _
      refine Eq.trans (step_eq ?_) e
      intro d m
      obtain ⟨z,k⟩ := step_domain e d m
      exact (ih (by omega) k).trans k.symm
end R5ZTipDepth
