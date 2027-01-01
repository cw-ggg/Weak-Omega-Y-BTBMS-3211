import R5ZTipDepthGraph

namespace R5ZTipDepth
open R5Z.Cantor.Queries
variable {X Y : Type} (A : LiftRun X) (P : Machine X Y)

/-- 检查头调用的统一深度，来源读写或反升层的失败与深度用尽分开。 -/
def enough : ℕ → X → Bool := Nat.rec (motive := fun _ => X → Bool) (fun _ => false)
  fun _ prev x => (children A P x).all prev

variable {A P} {D : LiftRun Y} {H : X → Prop} {x : X} {n r : ℕ}

theorem enough_succ : enough A P (n+1) x = true ↔ ∀ z ∈ children A P x, enough A P n z = true :=
  List.all_eq_true

theorem more (i : enough A P n x = true) (l : n ≤ r) : enough A P r x = true := by
  induction n generalizing x r with
  | zero => contradiction
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r => exact enough_succ.mpr fun _ m => ih (enough_succ.mp i _ m) (by omega)

theorem common {l : List X} (h : ∀ y ∈ l, ∃ n, enough A P n y = true) :
    ∃ n, ∀ y ∈ l, enough A P n y = true := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨n,i⟩ := h.1
    obtain ⟨k,j⟩ := ih h.2
    exact ⟨max n k,List.forall_mem_cons.mpr ⟨more i (le_max_left _ _),
      fun _ m => more (j _ m) (le_max_right _ _)⟩⟩

theorem finite : (∃ n, enough A P n x = true) ↔ Acc (Edge A P) x := by
  constructor
  · rintro ⟨n,h⟩
    induction n generalizing x with
    | zero => contradiction
    | succ n ih => exact .intro _ fun _ m => ih (enough_succ.mp h _ m)
  intro a
  induction a with
  | intro x _ ih =>
    obtain ⟨n,b⟩ := common (l := children A P x) ih
    exact ⟨n+1,enough_succ.mpr b⟩


theorem necessary {y : Y} (e : run A D P n x = some y) : enough A P n x = true := by
  induction n generalizing x y with
  | zero => contradiction
  | succ n ih =>
    apply enough_succ.mpr
    intro d m
    obtain ⟨_,k⟩ := step_domain e d m
    exact ih k

theorem steady (i : enough A P n x = true) (l : n ≤ r) :
    run A D P n x = run A D P r x := by
  induction n generalizing x r with
  | zero => contradiction
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      exact step_eq (f := run A D P n) (g := run A D P r)
        fun _ m => ih (enough_succ.mp i _ m) (by omega)

/-- 第一层 `none` 为深度不足。足深时内层原样保留全部失败。 -/
def eval (A : LiftRun X) (D : LiftRun Y) (P : Machine X Y) (n : ℕ) (x : X) :
    Option (Option Y) := if enough A P n x then some (run A D P n x) else none

noncomputable def limit (A : LiftRun X) (D : LiftRun Y) (P : Machine X Y) (x : X) : Option Y := by
  classical
  exact if h : ∃ n, enough A P n x = true then run A D P (Nat.find h) x else none

theorem value (i : enough A P n x = true) : run A D P n x = limit A D P x := by
  classical
  have h : ∃ k, enough A P k x = true := ⟨_,i⟩
  rw [limit,dif_pos h]
  exact (steady (Nat.find_spec h) (Nat.find_min' h i)).symm

theorem graph {y : Y} : run A D P n x = some y ↔
    enough A P n x = true ∧ limit A D P x = some y := by
  constructor
  · intro e
    have i := necessary e
    exact ⟨i,(value i).symm.trans e⟩
  rintro ⟨i,e⟩;exact (value i).trans e

theorem success {y : Y} : limit A D P x = some y ↔
    ∃ n, run A D P n x = some y := by
  constructor
  · intro e
    rw [limit] at e
    split at e
    · exact ⟨_,e⟩
    contradiction
  rintro ⟨_,e⟩;exact (graph.mp e).2

theorem equation : limit A D P x = step A D P (limit A D P) x := by
  by_cases a : Acc (Edge A P) x
  · obtain ⟨n,i⟩ := finite.mpr a
    rw [← value (more i (Nat.le_succ _))]
    exact step_eq (f := run A D P n) (g := limit A D P)
      fun _ m => value (enough_succ.mp (more i (Nat.le_succ _)) _ m)
  have e : limit A D P x = none := by rw [limit,dif_neg (mt finite.mp a)]
  rw [e]
  cases r : step A D P (limit A D P) x with
  | none => rfl
  | some y =>
    exfalso
    apply a
    constructor
    intro d m
    obtain ⟨_,k⟩ := step_domain r d m
    obtain ⟨_,h⟩ := success.mp k
    exact finite.mp ⟨_,necessary h⟩

theorem unique {f : X → Option Y} (rule : ∀ z, f z = step A D P f z)
    (a : Acc (Edge A P) x) : f x = limit A D P x := by
  induction a with
  | intro x _ ih =>
    rw [rule x,equation (x:=x)]
    exact step_eq fun d m => ih _ m

theorem unique_on (q : Closed A D P H) {f : X → Option Y} (rule : ∀ z, H z → f z = step A D P f z)
    (v : H x) (a : Acc (Edge A P) x) : f x = limit A D P x := by
  induction a with
  | intro x _ ih =>
    rw [rule _ v,equation (x:=x)]
    exact step_eq fun d m => ih _ m (valid q v m)
end R5ZTipDepth
