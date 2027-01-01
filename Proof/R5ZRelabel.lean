import R5ZFirstOrder
/-! 压号和预留空位只需在本次真正用到的高名上单射。 -/
set_option autoImplicit false
namespace R5Z.Charge
variable {α : Type} {f : ℕ → ℕ} {h : ℕ} {u v : Layer α}

noncomputable def codeMap (f : ℕ → ℕ) : Code α → Code α :=
  Code.rec (motive := fun _ => Code α) Code.low (Code.atom ∘ f) (fun _ _ a b => .plus a b)

theorem map_put (f : ℕ → ℕ) (e t : Code α) :
    codeMap f (put e t) = put (codeMap f e) (codeMap f t) := by
  cases e with
  | low | plus => rfl
  | atom i =>
    cases t with
    | low l => cases l <;> rfl
    | atom | plus => rfl

theorem trace_rename (f : ℕ → ℕ) (u : Layer α) : trace (rename f u) = (trace u).map f := by
  induction u with
  | low => rfl
  | tree h u v iu iv => rw [rename_tree,trace_tree,trace_tree,List.map_cons,List.map_append,iu,iv]

def Faithful (f : ℕ → ℕ) (u : Layer α) := ∀ i ∈ trace u, ∀ j ∈ trace u, f i = f j → i = j

theorem rename_drop (ok : Faithful f (.tree h u v)) : dropHead (f h) (rename f u) = dropHead h u := by
  cases u with
  | low => rfl
  | tree i t s =>
    have fi : f i = f h ↔ i = h :=
      ⟨ok i (by simp [trace_tree]) h (by simp [trace_tree]),fun w => congrArg f w⟩
    have b : (f i == f h) = (i == h) := by rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,fi]
    rw [rename_tree]
    cases t with
    | low l => cases l with
      | nil => rfl
      | cons => exact b
    | tree => exact b

theorem pack_rename (ok : Faithful f u) : pack (rename f u) = codeMap f (pack u) := by
  induction u with
  | low => rfl
  | tree h u v iu iv =>
    have a : Faithful f u := fun i m j n => ok i (by simp [trace_tree,m]) j (by simp [trace_tree,n])
    have b : Faithful f v := fun i m j n => ok i (by simp [trace_tree,m]) j (by simp [trace_tree,n])
    rw [rename_tree,pack_tree,pack_tree,map_put,stamp,stamp,rename_drop ok,iu a,iv b]
    cases dropHead h u <;> simp [map_put];rfl

theorem read_rename {e : Code α} (r : Reduced e) (ok : Faithful f (read e)) :
    read (codeMap f e) = rename f (read e) := by
  have a := pack_rename ok
  rw [pack_read r] at a
  rw [← a,read_pack]

theorem encode_rename {m n : ℕ} (a : sizeOf u ≤ m) (b : sizeOf (rename f u) ≤ n)
    (ok : Faithful f u) : encode n (rename f u) = codeMap f (encode m u) := by
  rw [encode_ok b,encode_ok a,pack_rename ok]

end R5Z.Charge
