import R5SeriesFigurePath

/-! 从左到右检查前缀，不符时仅降低当前列。先前已经吻合的部分不会再改变。 -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace R5Series.Figure

abbrev Test := ℕ → Data → Bool

def scan (f : Test) (N : ℕ) : ℕ → ℕ → Data → Option Data :=
  Nat.rec (motive:=fun _ => ℕ → Data → Option Data)
    (fun i p => if i = N then some p else none)
    (fun _ again i p =>
      if i = N then some p else
      if f (i+1) p then again (i+1) p else
      if 0 < top p i then again i (lower N i p) else none)

theorem scan_zero (f : Test) (N i : ℕ) (p : Data) :
    scan f N 0 i p = if i = N then some p else none := rfl

theorem scan_succ (f : Test) (N n i : ℕ) (p : Data) :
    scan f N (n+1) i p =
      if i = N then some p else
      if f (i+1) p then scan f N n (i+1) p else
      if 0 < top p i then scan f N n i (lower N i p) else none := rfl

def budget (N : ℕ) := (N-3)*(N+1)+N

def run (K N : ℕ) (f : Test) :=
  if 3 ≤ N then scan f N (budget N) 3 (seed K (N-3)) else none

variable {K N n i j r m : ℕ} {p q t : Data} {f : Test}

theorem done (f : Test) (N n : ℕ) (p : Data) : scan f N n N p = some p := by
  cases n
  · rw [scan_zero,if_pos rfl]
  rw [scan_succ,if_pos rfl]

theorem found (s : Script K N i p) (e : scan f N n i p = some q) : Reach K q := by
  induction n generalizing i p with
  | zero =>
    rw [scan_zero] at e
    split at e
    · cases Option.some.inj e;exact s.valid.1
    contradiction
  | succ n ih =>
    rw [scan_succ] at e
    rcases s.valid.2.2.2.eq_or_lt with rfl|l
    · rw [if_pos rfl] at e;cases Option.some.inj e;exact s.valid.1
    rw [if_neg l.ne] at e
    split at e
    · exact ih (s.advance l) e
    split at e
    · next h => exact ih (s.change l h) e
    contradiction

theorem sound (e : run K N f = some p) : Reach K p := by
  unfold run at e
  split at e
  · next h => exact found (.start h) e
  contradiction

def Matches (K : ℕ) (t : Data) (f : Test) := ∀ {i p}, 3 ≤ i → Reach K p →
  (f i p = true ↔ cut p i = cut t i)

def cost (N i : ℕ) (p : Data) := (N-i)*(N+1)+top p i

theorem Script.bound (s : Script K N i p) : top p i ≤ N := by
  have h := s.valid.2.1
  have l := s.valid.2.2.1
  rcases s.valid.2.2.2.eq_or_lt with rfl|e
  · unfold top
    have u : (cols p)[i]? = none := List.getElem?_eq_none (by change width p ≤ i;omega)
    rw [u];exact Nat.zero_le _
  exact (s.valid.1.good.earlier (by omega) (e.trans_eq h.symm)).le.trans e.le

theorem Script.forward (s : Script K N i p) (l : i < N) : cost N (i+1) p < cost N i p := by
  have a := (s.advance l).bound
  unfold cost
  rw [show N-i=N-(i+1)+1 by omega,Nat.succ_mul];omega

theorem Script.back (s : Script K N i p) (l : i < N) (h : 0 < top p i) :
    cost N i (lower N i p) < cost N i p :=
  Nat.add_lt_add_left (s.project l h).2 _

theorem run_to (m : Matches K t f) (s : Script K N i p) (e : cut p i = cut t i)
    (b : i < N → top t i ≤ top p i) :
    ∃ n, cost N i p ≤ n ∧ run K N f = scan f N n i p := by
  induction s with
  | start w =>
    refine ⟨budget N,Nat.add_le_add_left (Script.start (K:=K) w).bound _,?_⟩
    rw [run,if_pos w]
  | @advance i p s l ih =>
    have d : cut p i = cut t i := by rw [← cut_cut p (Nat.le_succ _),e,cut_cut _ (Nat.le_succ _)]
    have a : top t i = top p i := by
      rw [← top_cut t (Nat.lt_succ_self _),← e,top_cut p (Nat.lt_succ_self _)]
    obtain ⟨n,c,u⟩ := ih d (fun _ => a.le)
    have v := s.forward l
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    refine ⟨n,by omega,?_⟩
    rw [u,scan_succ,if_neg l.ne,if_pos ((m (by have := s.valid.2.2.1;omega) s.valid.1).mpr e)]
  | @change i p s l h ih =>
    obtain ⟨w,a⟩ := s.project l h
    have c := (b l).trans_lt a
    have ne : cut p (i+1) ≠ cut t (i+1) := by
      intro q
      exact c.ne (by rw [← top_cut t (Nat.lt_succ_self _),← q,top_cut p (Nat.lt_succ_self _)])
    obtain ⟨n,z,u⟩ := ih (w.symm.trans e) (fun _ => c.le)
    have v := s.back l h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    refine ⟨n,by omega,?_⟩
    rw [u,scan_succ,if_neg l.ne,if_neg (mt (m (by have := s.valid.2.2.1;omega) s.valid.1).mp ne),if_pos h]

theorem complete (m : Matches K p f) (s : Reach K p) : run K (width p) f = some p := by
  obtain ⟨n,_,u⟩ := run_to m s.script rfl (fun _ => le_rfl)
  exact u.trans (done _ _ _ _)

end R5Series.Figure
