import Mathlib.Order.WellFounded
/-! §11.6 双方各自在原始支撑下递归。中间升层只用可见大小和末位，
每次依赖只列到下一次自返调用。求值器本身不枚举良序初段。 -/
set_option autoImplicit false
namespace R5Z.Joint
variable {X Y : Type}

structure Program (X Y : Type) where
  calls : X → List X
  write : X → List Y → Y

namespace Program
variable (f : Program X Y)

def gather (r : X → Option Y) (l : List X) : Option (List Y) :=
  l.foldr (fun x q => (r x).bind fun y => q.map (y :: ·)) (some [])

def eval : ℕ → X → Option Y :=
  Nat.rec (motive := fun _ => X → Option Y) (fun _ => none)
    (fun _ r x => (gather r (f.calls x)).map (f.write x))

def Runs (x : X) (y : Y) := ∃ n, f.eval n x = some y

theorem extends_gather {r q : X → Option Y} (a : ∀ x y, r x = some y → q x = some y)
    (l : List X) (s : List Y) (b : gather r l = some s) : gather q l = some s := by
  induction l generalizing s with
  | nil => exact b
  | cons x l ih =>
    change (r x).bind (fun y => (gather r l).map (y :: ·)) = some s at b
    obtain ⟨y,e,c⟩ := Option.bind_eq_some_iff.mp b
    obtain ⟨t,v,rfl⟩ := Option.map_eq_some_iff.mp c
    change (q x).bind (fun y => (gather q l).map (y :: ·)) = _
    rw [a _ _ e,Option.bind_some,ih _ v];rfl

theorem stable_one (n : ℕ) (x : X) (y : Y) (h : f.eval n x = some y) :
    f.eval (n+1) x = some y := by
  induction n generalizing x y with
  | zero => contradiction
  | succ n ih =>
    change (gather (f.eval n) (f.calls x)).map (f.write x) = some y at h
    obtain ⟨s,b,rfl⟩ := Option.map_eq_some_iff.mp h
    exact Option.map_eq_some_iff.mpr ⟨_,extends_gather ih _ _ b,rfl⟩

theorem stable {m n : ℕ} {x : X} {y : Y} (le : m ≤ n) (e : f.eval m x = some y) :
    f.eval n x = some y := by
  induction n, le using Nat.le_induction with
  | base => exact e
  | succ n _ ih => exact f.stable_one n x y ih

theorem unique {x : X} {u v : Y} (a : f.Runs x u) (b : f.Runs x v) : u = v := by
  obtain ⟨m,h⟩ := a
  obtain ⟨n,k⟩ := b
  exact Option.some.inj ((f.stable (le_max_left m n) h).symm.trans (f.stable (le_max_right m n) k))

theorem gather_all (l : List X) (a : ∀ t ∈ l, ∃ y, f.Runs t y) :
    ∃ n s, gather (f.eval n) l = some s := by
  induction l with
  | nil => exact ⟨0,[],rfl⟩
  | cons x l ih =>
    obtain ⟨y,m,e⟩ := a x (by simp)
    obtain ⟨n,w,g⟩ := ih (fun t u => a t (List.mem_cons_of_mem x u))
    have h : gather (f.eval (max m n)) l = some w := extends_gather
      (fun _ _ r => f.stable (le_max_right m n) r) l w g
    refine ⟨max m n, y :: w,?_⟩
    change (f.eval (max m n) x).bind (fun q => (gather _ l).map (q :: ·)) = _
    rw [f.stable (le_max_left m n) e,Option.bind_some,h];rfl

end Program

structure Side (X : Type) [LinearOrder X] where
  legal : X → Prop
  real : X → Prop
  cost : X → ℕ
  wf : WellFounded (fun x y : Subtype legal => x.val < y.val)

variable [LinearOrder X]

def Descends (A : Side X) (f : Program X Y) :=
  ∀ x, A.legal x → ∀ u ∈ f.calls x, A.legal u ∧ u < x

theorem terminates {A : Side X} {f : Program X Y} (a : Descends A f) {x : X} (h : A.legal x) :
    ∃ y, f.Runs x y := by
  suffices ∀ t : Subtype A.legal, ∃ y, f.Runs t.val y from this ⟨x,h⟩
  intro t
  induction t using A.wf.induction with
  | h t ih =>
    have small : ∀ u ∈ f.calls t.val, ∃ y, f.Runs u y := by
      intro u m
      obtain ⟨k,l⟩ := a _ t.property u m
      exact ih ⟨u,k⟩ l
    obtain ⟨n,s,g⟩ := f.gather_all _ small
    exact ⟨_,n+1,Option.map_eq_some_iff.mpr ⟨s,g,rfl⟩⟩

/-- 保留未压的高名字典。仅对上层词内的节点另作一次压号。 -/
structure Lift (X : Type) where
  stable : X → Bool
  start : X → List X
  high : X → List X
  nodes : X → List X
  shrink : X → X → X
  budget : X → ℕ

namespace Lift
variable (l : Lift X)

def pieces (x : X) : List X := l.high x ++ (l.nodes x).map (l.shrink x)

def atoms : ℕ → X → List X :=
  Nat.rec (motive := fun _ => X → List X) (fun _ => [])
    (fun _ f x => if l.stable x then [x] else (l.pieces x).flatMap f)

def requests (h : X) := (l.start h).flatMap (fun t => l.atoms (l.budget t + 1) t)

structure Law (A : Side X) : Prop where
  shape : ∀ t, A.real t → (l.stable t = true ↔ A.legal t)
  entry : ∀ h, A.legal h → ∀ t ∈ l.start h, A.real t ∧ t < h
  high : ∀ t, A.real t → l.stable t = false → ∀ u ∈ l.high t,
    A.real u ∧ u < t ∧ l.budget u < l.budget t
  word : ∀ h, A.legal h → ∀ t, A.real t → t < h → l.stable t = false → ∀ u ∈ l.nodes t,
    u < h ∧ l.shrink t u ≤ u ∧ A.real (l.shrink t u) ∧ l.budget (l.shrink t u) < l.budget t

variable {l} {A : Side X} (a : l.Law A)
include a

theorem pieces_below {h t : X} (k : A.legal h) (r : A.real t) (d : t < h)
    (b : l.stable t = false) {u : X} (m : u ∈ l.pieces t) :
    A.real u ∧ u < h ∧ l.budget u < l.budget t := by
  rcases List.mem_append.mp m with f|f
  · obtain ⟨s,c,z⟩ := a.high t r b _ f
    exact ⟨s,c.trans d,z⟩
  obtain ⟨v,e,rfl⟩ := List.mem_map.mp f
  obtain ⟨s,c,z,p⟩ := a.word h k t r d b _ e
  exact ⟨z,c.trans_lt s,p⟩


theorem atoms_stable {h t : X} (k : A.legal h) (r : A.real t) (d : t < h)
    {m n : ℕ} (b : l.budget t < n) (c : l.budget t < m) : l.atoms n t = l.atoms m t := by
  induction n generalizing t m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      change (if l.stable t then [t] else (l.pieces t).flatMap (l.atoms n)) =
        (if l.stable t then [t] else (l.pieces t).flatMap (l.atoms m))
      split
      · rfl
      next z =>
        rw [List.flatMap_def,List.flatMap_def]
        apply congrArg List.flatten
        apply List.map_congr_left
        intro u i
        obtain ⟨s,p,v⟩ := pieces_below a k r d (Bool.eq_false_iff.mpr z) i
        exact ih s p (by omega) (by omega)

theorem atoms_below {h t u : X} (k : A.legal h) (r : A.real t) (d : t < h)
    {n : ℕ} (m : u ∈ l.atoms n t) : A.legal u ∧ u < h := by
  induction n generalizing t with
  | zero => contradiction
  | succ n ih =>
    change u ∈ (if l.stable t then [t] else (l.pieces t).flatMap (l.atoms n)) at m
    split at m
    · next e => obtain rfl := List.mem_singleton.mp m;exact ⟨(a.shape _ r).mp e,d⟩
    next e =>
      obtain ⟨v,g,w⟩ := List.mem_flatMap.mp m
      obtain ⟨s,p,_⟩ := pieces_below a k r d (Bool.eq_false_iff.mpr e) g
      exact ih s p w

theorem descent (write : X → List Y → Y) : Descends A ⟨l.requests,write⟩ := by
  intro h k u m
  obtain ⟨t,g,w⟩ := List.mem_flatMap.mp m
  obtain ⟨r,d⟩ := a.entry h k _ g
  exact atoms_below a k r d w

theorem finite (write : X → List Y → Y) {h : X} (k : A.legal h) :
    ∃ n y, (Program.mk l.requests write).eval n h = some y := by
  obtain ⟨y,n,v⟩ := terminates (descent a write) k
  exact ⟨n,y,v⟩

end Lift
end R5Z.Joint
