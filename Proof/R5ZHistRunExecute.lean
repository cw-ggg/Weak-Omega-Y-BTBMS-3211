import R5ZHistRunStep
/-! 每个键只有三种结果。内层 none 是无改动，外层 none 表示不能完成所要求的实物检验。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x : ℕ} {A P R : Stack} {a b c : Column} {D H G V E : Forest} {s : List Key} {t u : Patch} {K : Menu}

inductive Tick (A : Stack) (b : Column) (D : Forest) (s : List Key) : Option Patch → Prop where
  | skip : ¬ Matched A.length b s D → Tick A b D s none
  | flat {P R : Stack} {V G : Forest} : Draw A.length b s D P R V → Closes (A ++ [b]) (project A.length V) G →
      G ≤ forest P → Tick A b D s none
  | grow {t : Patch} : t.before = D → t.fee = s → Write A b t → Tick A b D s (some t)

theorem clash (d : Draw A.length b t.fee t.before P R V) (g : Closes (A ++ [b]) (project A.length V) G)
    (l : G ≤ forest P) (k : Write A b t) : False := by
  obtain ⟨rfl,rfl,rfl⟩ := d.same k.read
  obtain rfl := Protect.close_same g k.close
  exact k.growth.not_ge l

theorem written_unique (k : Write A b t) (j : Write A b u) (d : t.before = u.before)
    (p : t.fee = u.fee) (f : Fit (A.length+1) t.new) : t = u := by
  obtain ⟨s,D,P,R,V,G,W,F⟩ := t
  obtain ⟨s',D',P',R',V',G',W',F'⟩ := u
  dsimp only at d p f
  subst s' D'
  obtain ⟨rfl,rfl,rfl⟩ := k.read.same j.read
  obtain rfl := Protect.close_same k.close j.close
  obtain ⟨_,_,uniq⟩ := introduce_unique A b s f.1
  have eq : W = W' := (uniq _ k.introduce).trans (uniq _ j.introduce).symm
  subst W'
  have r : F = F' := shift_inj _ _ (cols_inj (List.append_cancel_left (k.tail.symm.trans j.tail)))
  subst F';rfl

theorem Tick.unique {o u : Option Patch} (k : Tick A b D s o) (j : Tick A b D s u)
    (f : ∀ t, o = some t → Fit (A.length+1) t.new) : o = u := by
  cases k with
  | skip m =>
    cases j with
    | grow e y h => exact (m (e ▸ y ▸ h.read.matched)).elim
    | _ => rfl
  | flat a g l =>
    cases j with
    | grow e y h => subst D s;exact (clash a g l h).elim
    | _ => rfl
  | grow e y h =>
    subst D s
    cases j with
    | skip m => exact (m h.read.matched).elim
    | flat a g l => exact (clash a g l h).elim
    | grow e y q => exact congrArg some (written_unique h q e.symm y.symm (f _ rfl))

noncomputable section
open Classical in
noncomputable def attempt (A : Stack) (b : Column) (D : Forest) (s : List Key) : Option (Option Patch) :=
  if h : ∃ u, Tick A b D s u then some h.choose else none

theorem attempted {o : Option Patch} (eq : attempt A b D s = some o) : Tick A b D s o := by
  unfold attempt at eq
  split at eq
  · rename_i h;exact (Option.some.inj eq) ▸ h.choose_spec
  contradiction

def exec (A : Stack) (b : Column) (K : Menu) : Forest → Option (List Patch) :=
  K.foldr (fun s (k : Forest → Option (List Patch)) D => do
    match ← attempt A b D s with
    | none => k D
    | some t => return t :: (← k (t.result A.length))) (fun _ => some [])

@[simp] theorem exec_nil (A : Stack) (b : Column) (D : Forest) : exec A b [] D = some [] := rfl

theorem exec_step (A : Stack) (b : Column) (s : List Key) (K : Menu) (D : Forest) :
    exec A b (s::K) D = (do
      match ← attempt A b D s with
      | none => exec A b K D
      | some t => return t :: (← exec A b K (t.result A.length))) := rfl

def menu (x : ℕ) (D : Forest) : Menu :=
  if (D.cols.head?.bind fun a => PhysBT.parent (priceRow (x+1) a) 0) = some x then candidates x D else []

def execute (A : Stack) (b : Column) (D : Forest) := exec A b (menu A.length D) D
end

theorem menu_order (x : ℕ) (D : Forest) : (menu x D).Pairwise (· < ·) := by
  unfold menu;split
  · exact candidates_sorted _ _
  simp

theorem exec_cons {U : List Patch} (eq : exec A b (s::K) D = some U) :
    Tick A b D s none ∧ exec A b K D = some U ∨
    ∃ t T, U = t :: T ∧ Tick A b D s (some t) ∧ exec A b K (t.result A.length) = some T := by
  cases a : attempt A b D s with
  | none => simp [exec_step,a] at eq
  | some o =>
    cases o with
    | none => exact .inl ⟨attempted a,by simpa [exec_step,a] using eq⟩
    | some t =>
      cases h : exec A b K (t.result A.length) with
      | none => simp [exec_step,a,h] at eq
      | some T => exact .inr ⟨t,T,by simpa [exec_step,a,h] using eq.symm,attempted a,h⟩

def log (x : ℕ) (U : List Patch) : Log := U.map fun t => (t.fee,t.result x)

def finalBody (x : ℕ) (D : Forest) (U : List Patch) := U.foldl (fun _ t => t.result x) D

theorem tick_write (h : Tick A b D s (some t)) : t.before = D ∧ t.fee = s ∧ Write A b t := by
  cases h with
  | grow a e k => exact ⟨a,e,k⟩

theorem written {U : List Patch} (eq : exec A b K D = some U) : ∀ t ∈ U, t.fee ∈ K ∧ Write A b t := by
  induction K generalizing D U with
  | nil => simp only [exec_nil,Option.some.injEq] at eq;subst U;simp
  | cons s K ih =>
    rcases exec_cons eq with ⟨_,y⟩|⟨t,T,rfl,k,y⟩
    · exact fun _ m => ⟨List.mem_cons_of_mem _ (ih y _ m).1,(ih y _ m).2⟩
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨List.mem_cons.mpr (.inl (tick_write k).2.1),(tick_write k).2.2⟩
    exact ⟨List.mem_cons_of_mem _ (ih y _ m).1,(ih y _ m).2⟩

theorem first {U : List Patch} (eq : exec A b K D = some (t::U)) : t.before = D := by
  induction K with
  | nil => simp at eq
  | cons s K ih =>
    rcases exec_cons eq with ⟨_,y⟩|⟨_,_,e,k,_⟩
    · exact ih y
    obtain ⟨rfl,_⟩ := List.cons.inj e;exact (tick_write k).1

end R5Z.HistRun
