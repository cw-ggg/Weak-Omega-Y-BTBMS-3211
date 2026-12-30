import R5SeriesFigureAnyOrd

/-! 只展开普通森林，两个父号按字典序下降。目标外列数给出三次步数界。 -/
set_option autoImplicit false
set_option maxHeartbeats 940000
namespace R5Series.Figure.All
open BTBMS (Forest)
open Digit (parent)
variable {K j i N n m r : ℕ} {p q : Data} {x : Forest}

abbrev Test := ℕ → Forest → Bool

def scan (f : Test) (N : ℕ) : ℕ → ℕ → Forest → Option Forest :=
  Nat.rec (motive:=fun _ => ℕ → Forest → Option Forest)
    (fun i x => if i = N then some x else none)
    (fun _ again i x => if i = N then some x else
      if f (i+1) x then again (i+1) x else
      if 0 < first x i then again i (shift N i x) else none)

def size (N : ℕ) := (N+1)*(N+1)

def budget (N : ℕ) := (N-3+1)*size N

def run (K N : ℕ) (f : Test) :=
  if 3 ≤ N then scan f N (budget N) 3 (Ladder.ordinary 8 K (some (N-3))) else none

def score (N i : ℕ) (p : Data) := first p.2 i * (N+1) + top p i

def cost (N i : ℕ) (p : Data) := (N-i)*size N + score N i p

structure State (K N i : ℕ) (p : Data) : Prop where
  good : Good K p
  len : width p = N
  pos : 3 ≤ i
  bound : i ≤ N

namespace State

theorem start (K : ℕ) (w : 3 ≤ N) : State K N 3 (seed K (N-3)) :=
  ⟨good_seed _ _,by rw [width_seed];omega,le_rfl,w⟩

theorem here (s : State K N i p) (l : i < N) : Here K N i p := ⟨s.good,s.len,s.pos,l⟩

theorem advance (s : State K N i p) (l : i < N) : State K N (i+1) p :=
  ⟨s.good,s.len,s.pos.trans (Nat.le_succ _),l⟩

theorem back (s : State K N i p) (l : i < N) (v : 0 < first p.2 i) : State K N i (change N i p) := by
  have t := ((s.here l).next v).1
  exact ⟨t.good,t.len,t.pos,t.under.le⟩

theorem small (s : State K N i p) : score N i p < size N := by
  have a : first p.2 i ≤ N ∧ top p i ≤ N := by
    rcases s.bound.eq_or_lt with rfl|l
    · have e : (cols p)[i]? = none := List.getElem?_eq_none s.len.le
      rw [first,show cols ([],p.2) = cols p from rfl,e,top,e]
      exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    have f := (s.here l).fields
    have u := f.1
    have v := f.2.2.2.1
    omega
  unfold score size
  have q := Nat.mul_le_mul_right (N+1) a.1
  rw [Nat.succ_mul N];omega

theorem start_cost (s : State K N 3 p) : cost N 3 p ≤ budget N := by
  rw [cost,budget,Nat.succ_mul];exact Nat.add_le_add_left s.small.le _

theorem forward (s : State K N i p) (l : i < N) : cost N (i+1) p < cost N i p := by
  have a := (s.advance l).small
  rw [cost,cost,show N-i=N-(i+1)+1 by omega,Nat.succ_mul];omega

theorem down (s : State K N i p) (l : i < N) (v : 0 < first p.2 i) :
    cost N i (change N i p) < cost N i p := by
  obtain ⟨t,a,k⟩ := (s.here l).next v
  have q := below a t.fields.2.2.2.2 (s.here l).fields.2.2.2.2 k
  have b := t.fields.2.2.2.1.trans_lt t.fields.1
  rw [cost,cost]
  apply Nat.add_lt_add_left
  unfold score
  rcases q with h|⟨h,z⟩
  · have w := Nat.mul_le_mul_right (N+1) h
    rw [Nat.succ_mul] at w;omega
  rw [h];omega

end State

variable {f : Test}

theorem step (f : Test) (N n i : ℕ) (p : Data) :
    scan f N (n+1) i p.2 = if i = N then some p.2 else
      if f (i+1) p.2 then scan f N n (i+1) p.2 else
      if 0 < first p.2 i then scan f N n i (change N i p).2 else none := by
  rw [← shift_eq];rfl

theorem done (f : Test) (N n : ℕ) (x : Forest) : scan f N n N x = some x := by
  cases n <;> simp [scan]

theorem found (s : State K N i p) (e : scan f N n i p.2 = some x) : ∃ y, Good K (y,x) := by
  induction n generalizing i p with
  | zero =>
    change (if i = N then some p.2 else none) = some x at e
    split at e
    · cases Option.some.inj e;exact ⟨p.1,s.good⟩
    contradiction
  | succ n ih =>
    rw [step] at e
    rcases s.bound.eq_or_lt with rfl|l
    · rw [if_pos rfl] at e;cases Option.some.inj e;exact ⟨p.1,s.good⟩
    rw [if_neg l.ne] at e
    split at e
    · exact ih (s.advance l) e
    split at e
    · next h => exact ih (s.back l h) e
    contradiction

theorem sound (e : run K N f = some x) : ∃ y, Good K (y,x) := by
  unfold run at e;split at e
  · next w => exact found (.start K w) e
  contradiction

def Matches (K : ℕ) (q : Data) (f : Test) := ∀ {i p}, 3 ≤ i → Good K p →
  (f i p.2 = true ↔ (cols q).take i = (cols p).take i)

theorem reach (d : Double K q.2) (w : width q = N) (m : Matches K q f) (s : State K N i p)
    (e : (cols q).take i = (cols p).take i) (l : q.2 ≤ p.2) (v : cost N i p ≤ n) :
    scan f N n i p.2 = some q.2 := by
  induction n generalizing p i with
  | zero =>
    rcases s.bound.eq_or_lt with rfl|u
    · rw [done]
      rw [List.take_of_length_le w.le,List.take_of_length_le s.len.le] at e
      exact congrArg some (cols_inj e).symm
    have := s.forward u;omega
  | succ n ih =>
    rcases s.bound.eq_or_lt with rfl|u
    · rw [done]
      rw [List.take_of_length_le w.le,List.take_of_length_le s.len.le] at e
      exact congrArg some (cols_inj e).symm
    rw [step,if_neg u.ne]
    have a := m (s.advance u).pos s.good
    split
    · next h => exact ih (s.advance u) (a.mp h) l (Nat.le_of_lt_succ ((s.forward u).trans_le v))
    next h =>
      obtain ⟨b,t⟩ := descend d w (s.here u) e l (mt a.mpr h)
      rw [if_pos b]
      exact ih (s.back u b) (e.trans ((s.here u).next b).2.1.symm) t
        (Nat.le_of_lt_succ ((s.down u b).trans_le v))

theorem complete (d : Double K q.2) (m : Matches K q f) : run K (width q) f = some q.2 := by
  have s := State.start K d.wide
  rw [run,if_pos d.wide]
  exact reach d rfl m s (d.base.trans (double s.good).base.symm) (d.bound rfl) s.start_cost

end R5Series.Figure.All
