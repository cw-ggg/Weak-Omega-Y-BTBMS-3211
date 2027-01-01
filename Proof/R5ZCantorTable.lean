import R5ZCantorRename
/-! A single sorted dictionary for all weak zones of a head. -/
set_option autoImplicit false
namespace R5Z.Cantor.Table
open Form
open Ordinal hiding zero
open scoped Ordinal
variable {α : Type}

def collectStep (prev : Form α → List α) : Form α → List α
  | zero => []
  | atom x => [x]
  | more a b => prev a ++ prev b

def collect : ℕ → Form α → List α :=
  Nat.rec (motive := fun _ => Form α → List α) (fun _ => []) (fun _ => collectStep)

theorem collect_eq {n : ℕ} {a : Form α} (h : depth a ≤ n) : collect n a = leaves a := by
  induction n generalizing a with
  | zero => exact ((depth_pos _).not_ge h).elim
  | succ n ih =>
    cases a with
    | zero | atom => rfl
    | more e t =>
      change max (depth e) (depth t) + 1 ≤ n+1 at h
      exact congrArg₂ (· ++ ·) (ih (a:=e) (by omega)) (ih (a:=t) (by omega))

variable [LinearOrder α] {w : List α} {x y : α} {i j : ℕ}

def names (xs : List (Sized α)) : List α :=
  ((xs.flatMap fun a => collect a.budget a.term).insertionSort (· ≤ ·)).dedup

theorem inside {xs : List (Sized α)} : x ∈ names xs ↔ ∃ a ∈ xs, x ∈ leaves a.term := by
  simp only [names,List.mem_dedup,List.mem_insertionSort,List.mem_flatMap]
  exact exists_congr fun a => by rw [collect_eq a.bound]

theorem sorted (xs : List (Sized α)) : (names xs).Pairwise (· < ·) := by
  let l := (xs.flatMap fun a => collect a.budget a.term).insertionSort (· ≤ ·)
  have h : l.dedup.Pairwise (· ≤ ·) := (List.pairwise_insertionSort _ _).sublist (List.dedup_sublist l)
  exact List.Pairwise.imp₂ (fun _ _ p q => lt_of_le_of_ne p q) h (List.nodup_dedup l)

def number (w : List α) (x : α) := if x ∈ w then some (w.idxOf x) else none

theorem lookup_lt (p : w.Pairwise (· < ·)) (e : w[i]? = some x) (f : w[j]? = some y) :
    i < j ↔ x < y := by
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp e
  obtain ⟨k,rfl⟩ := List.getElem?_eq_some_iff.mp f
  have g := List.pairwise_iff_getElem.mp p
  refine ⟨g i j h k,fun l => ?_⟩
  rcases lt_trichotomy i j with t|rfl|t
  · exact t
  · exact (lt_irrefl _ l).elim
  exact ((g j i k h t).not_ge l.le).elim

theorem lookup (p : w.Pairwise (· < ·)) : number w x = some i ↔ w[i]? = some x := by
  unfold number
  constructor
  · split
    · next h => intro e;rw [← Option.some.inj e];exact List.getElem?_idxOf h
    simp
  intro e
  have m := List.mem_of_getElem? e
  have z := List.getElem?_idxOf m
  have g : w.idxOf x = i := le_antisymm (not_lt.mp (mt (lookup_lt p e z).mp (lt_irrefl _)))
    (not_lt.mp (mt (lookup_lt p z e).mp (lt_irrefl _)))
  rw [if_pos m,g]

structure Valid (r : α → Ordinal.{0}) (w : List α) : Prop where
  order : w.Pairwise (· < ·)
  fixed : ∀ x ∈ w, ω ^ r x = r x
  rank : ∀ x ∈ w, ∀ y ∈ w, (x < y ↔ r x < r y)

variable {r : α → Ordinal.{0}}

theorem valid {xs : List (Sized α)} (l : Accurate r (fun x y => decide (x < y)))
    (h : ∀ a ∈ xs, Normal r a.term) : Valid r (names xs) := by
  have q : ∀ x ∈ names xs, ω ^ r x = r x := by
    intro x m
    obtain ⟨a,k,v⟩ := inside.mp m
    exact (supported (h a k) x v).1
  exact ⟨sorted _,q,fun x m y n => by simpa using l x y (q x m) (q y n)⟩

theorem Valid.increasing (v : Valid r w) : Increasing r Small.score (fun a i => number w a = some i) := by
  refine ⟨fun _ _ => Small.epsilon _,?_⟩
  intro x y i j p q
  have b := (lookup v.order).mp p
  have c := (lookup v.order).mp q
  rw [Small.increase.lt_iff_lt,lookup_lt v.order b c,v.rank x (List.mem_of_getElem? b) y (List.mem_of_getElem? c)]

theorem Valid.back (v : Valid r w) : Increasing Small.score r (fun i a => w[i]? = some a) := by
  refine ⟨fun h _ => v.fixed _ (List.mem_of_getElem? h),?_⟩
  intro i j x y b c
  exact (v.increasing.lt ((lookup v.order).mpr b) ((lookup v.order).mpr c)).symm

def compress (w : List α) := changeNames (number w)
def expand (w : List α) := changeNames (fun i : ℕ => w[i]?)

theorem accepts_iff {s : Sized α} : (∃ t, compress w s = some t) ↔ ∀ x ∈ leaves s.term, x ∈ w := by
  rw [compress,accepts]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  by_cases h : x ∈ w <;> simp [number,h]

omit [LinearOrder α] in
theorem expand_iff {t : Small.Label} : (∃ a, expand w t = some a) ↔ ∀ i ∈ leaves t.term, i < w.length := by
  rw [expand,accepts]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  exact ⟨fun ⟨_,e⟩ => (List.getElem?_eq_some_iff.mp e).choose,fun h => ⟨_,List.getElem?_eq_getElem h⟩⟩

theorem full {xs : List (Sized α)} {s : Sized α} (m : s ∈ xs) : ∃ t, compress (names xs) s = some t :=
  accepts_iff.mpr fun _ k => inside.mpr ⟨s,m,k⟩

theorem roundtrip (p : w.Pairwise (· < ·)) (s : Sized α) (t : Small.Label) :
    (∃ u, compress w s = some u ∧ u.term = t.term) ↔
      ∃ v, expand w t = some v ∧ v.term = s.term := change_inverse (fun _ _ => lookup p) s t

end R5Z.Cantor.Table
