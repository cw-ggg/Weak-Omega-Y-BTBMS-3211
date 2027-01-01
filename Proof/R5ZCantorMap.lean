import R5ZCantorRank
/-! A bounded evaluator for Expr::map with a partial map on the leaves. -/
set_option autoImplicit false
namespace R5Z.Cantor
open Form
variable {α β : Type}

def visit (f : α → Option β) (next : Form α → Option (Form β)) : Form α → Option (Form β)
  | zero => some zero
  | atom a => (f a).map atom
  | more e t => do
    let x ← next e
    let y ← next t
    return more x y

def run (f : α → Option β) : ℕ → Form α → Option (Form β) :=
  Nat.rec (motive := fun _ => Form α → Option (Form β)) (fun _ => none) (fun _ => visit f)

noncomputable def depth : Form α → ℕ :=
  Form.rec (motive := fun _ => ℕ) 1 (fun _ => 1) (fun _ _ a b => max a b + 1)

noncomputable def leaves : Form α → List α :=
  Form.rec (motive := fun _ => List α) [] (fun x => [x]) (fun _ _ a b => a ++ b)

variable {f : α → Option β} {g : β → Option α} {n : ℕ}
variable {a e t : Form α} {b u v : Form β}

theorem next (f : α → Option β) (n : ℕ) (t : Form α) :
    run f (n+1) t = visit f (run f n) t := rfl

theorem run_more : run f (n+1) (more e t) = some b ↔
    ∃ u v, run f n e = some u ∧ run f n t = some v ∧ b = more u v := by
  simp only [next, visit, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
  constructor
  · rintro ⟨u,a,v,c,h⟩;exact ⟨u,v,a,c,h.symm⟩
  · rintro ⟨u,v,a,c,rfl⟩;exact ⟨u,a,v,c,rfl⟩

theorem leaf {x : α} : run f (n+1) (atom x) = some b ↔ ∃ y, f x = some y ∧ b = atom y := by
  simp only [next,visit,Option.map_eq_some_iff,eq_comm (a := b)]

theorem inverse (inv : ∀ x y, f x = some y ↔ g y = some x)
    (h : run f n a = some b) : run g n b = some a := by
  induction n generalizing a b with
  | zero => contradiction
  | succ n ih =>
    cases a with
    | zero => obtain rfl := (Option.some.inj h).symm; rfl
    | atom x =>
      obtain ⟨y,l,rfl⟩ := leaf.mp h
      exact leaf.mpr ⟨x,(inv x y).mp l,rfl⟩
    | more e t =>
      obtain ⟨u,v,l,m,rfl⟩ := run_more.mp h
      exact run_more.mpr ⟨e,t,ih l,ih m,rfl⟩

theorem domain : (∃ b, run f n a = some b) ↔
    depth a ≤ n ∧ ∀ x ∈ leaves a, ∃ y, f x = some y := by
  induction a generalizing n with
  | zero => cases n <;> simp [run,visit,depth,leaves]
  | atom x =>
    cases n with
    | zero => simp [run,depth]
    | succ n =>
      change (∃ b, run f (n+1) (atom x) = some b) ↔ 1 ≤ n+1 ∧ ∀ z ∈ [x], ∃ y, f z = some y
      simp [leaf]
  | more e t ie it =>
    change _ ↔ max (depth e) (depth t) + 1 ≤ n ∧ ∀ x ∈ leaves e ++ leaves t, ∃ y, f x = some y
    cases n with
    | zero => simp [run]
    | succ n =>
      rw [Nat.succ_le_succ_iff,max_le_iff,List.forall_mem_append,and_and_and_comm,← ie,← it]
      constructor
      · rintro ⟨b,h⟩
        obtain ⟨u,v,p,q,_⟩ := run_more.mp h
        exact ⟨⟨u,p⟩,⟨v,q⟩⟩
      · rintro ⟨⟨u,p⟩,⟨v,q⟩⟩
        exact ⟨_,run_more.mpr ⟨u,v,p,q,rfl⟩⟩

variable {r : α → Ordinal.{0}} {s : β → Ordinal.{0}}

theorem evaluation (l : ∀ x y, f x = some y → r x = s y) (h : run f n a = some b) :
    val r a = val s b ∧ (parts a).map (val r) = (parts b).map (val s) := by
  induction n generalizing a b with
  | zero => contradiction
  | succ n ih =>
    cases a with
    | zero => obtain rfl := (Option.some.inj h).symm;exact ⟨rfl,rfl⟩
    | atom x =>
      obtain ⟨y,p,rfl⟩ := leaf.mp h
      exact ⟨l x y p,congrArg (fun z => [z]) (l x y p)⟩
    | more e t =>
      obtain ⟨u,v,p,q,rfl⟩ := run_more.mp h
      refine ⟨by rw [val_more,val_more,(ih p).1,(ih q).1],?_⟩
      change val r e :: (parts t).map (val r) = val s u :: (parts v).map (val s)
      rw [(ih p).1,(ih q).2]

theorem normal (l : ∀ x y, f x = some y → r x = s y)
    (h : run f n a = some b) (p : Normal r a) : Normal s b := by
  induction n generalizing a b with
  | zero => contradiction
  | succ n ih =>
    cases p with
    | empty => obtain rfl := (Option.some.inj h).symm; exact .empty
    | @leaf x w =>
      obtain ⟨y,m,rfl⟩ := leaf.mp h
      exact .leaf (by rw [← l x y m];exact w)
    | @add e t j k bound _ =>
      obtain ⟨u,v,p,q,rfl⟩ := run_more.mp h
      apply Normal.add (ih p j) (ih q k)
      · intro d m
        have hv := List.mem_map_of_mem (f := val s) m
        rw [← (evaluation l q).2] at hv
        obtain ⟨c,hc,z⟩ := List.mem_map.mp hv
        rw [← z,← (evaluation l p).1]
        exact bound _ hc
      · intro y eq e0
        subst u v
        have a := (evaluation l h).1
        have w := Normal.rise (Normal.add j k bound (by assumption)) (by simp)
        rw [a,val_more,val_zero,val_atom,add_zero] at w
        have z := (ih p j).fixed.mpr ⟨_,rfl⟩
        rw [val_atom] at z
        rw [z,z] at w
        exact lt_irrefl _ w

end R5Z.Cantor
