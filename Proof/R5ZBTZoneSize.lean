import R5ZBTZoneScan

/-! 原子数在实际分量拆分、取对数和递归中均不增加。这些界不使用弱区的标准性。 -/
set_option maxHeartbeats 1400000
namespace R5ZBTZone
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT
open R5Series.Figure.Gate (pullB)
open R5ZCheck.Outer (components reset chunks split_cons lower reset_cons)
open R5Z.Cantor (leaves number put Form Sized)
open R5Z.Cantor.BT (cnf piece)

variable {cs : List Column} {n : ℕ} {a d v : Forest}

theorem split_mass (cs : List Column) :
    mass (R5ZCheck.Outer.split [] cs).1 + ((chunks [] cs).map mass).sum = mass cs := by
  unfold chunks
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [split_cons,cons_mass c cs]
    split
    · next h =>
      subst c
      simp only [List.map_cons,List.sum_cons,show mass [] = 0 from rfl]
      rw [cons_mass [] (R5ZCheck.Outer.split [] cs).1];omega
    · dsimp only;rw [cons_mass c (R5ZCheck.Outer.split [] cs).1];omega

theorem reset_mass (xs : List (List Column)) : ((reset xs).map mu).sum = (xs.map mass).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have g : mu ∘ lower x.length = mu := funext fun F => mu_map _ F
    rw [reset_cons,List.map_cons,List.map_map,g,List.map_cons,List.sum_cons,List.sum_cons,ih]

theorem parts_mass (v : Forest) : ((components v).map mu).sum ≤ mu v := by
  rw [components,reset_mass]
  have k := split_mass v.cols
  simp only [mass,mu_cols] at k;omega

theorem combine_mass (xs : List Forest) : mu (combine xs) = (xs.map mu).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change mu (R5Global.plus x (combine xs)) = _
    rw [R5Global.plus,mu_app,mu_cols,mu_cols,shift,mu_map,ih,List.map_cons,List.sum_cons]

theorem prepend_mass (x : Forest) (xs : List Forest) :
    mu (combine (prepend x xs)) ≤ mu x + (xs.map mu).sum := by
  rw [combine_mass]
  cases xs with
  | nil => exact le_rfl
  | cons y ys =>
    rw [prepend];split
    · exact le_rfl
    exact Nat.le_add_left _ _

theorem separate_mass (v : Forest) : mu (separate v).1 + mu (separate v).2 = mu v := by
  simp only [separate,pullB,mu_map]
  rw [← mass,← mass,strip_mass,← mu_app,List.take_append_drop,mu_cols]

theorem log_mass (v : Forest) : mu (logB v) ≤ mu v := by
  have b := separate_mass v
  unfold logB
  generalize separate v = t at *
  obtain ⟨x,y⟩ := t
  change mu x + mu y = _ at b
  dsimp only
  split
  · exact (Nat.le_add_left _ _).trans_eq b
  exact (prepend_mass _ _).trans ((Nat.add_le_add_left (parts_mass _) _).trans_eq b)

theorem number_mem (xs : List (Form Forest)) :
    a ∈ leaves (number xs) ↔ ∃ x ∈ xs, a ∈ leaves x := by
  induction xs with
  | nil => simp [number,leaves]
  | cons x xs ih =>
    have f (u v : Form Forest) : leaves (put u v) = leaves u ++ leaves v := by
      cases u <;> cases v <;> rfl
    change a ∈ leaves (put x (number xs)) ↔ _
    rw [f,List.mem_append,ih];simp

theorem read_mass (m : a ∈ leaves (R5Z.Cantor.BT.readAt n v).term) : mu a ≤ mu v := by
  induction n generalizing v with
  | zero => contradiction
  | succ n ih =>
    change a ∈ leaves (Sized.collect ((components v).map (piece (R5Z.Cantor.BT.readAt n)))).term at m
    rw [Sized.form,number_mem] at m
    obtain ⟨_,h,b⟩ := m
    obtain ⟨_,k,rfl⟩ := List.mem_map.mp h
    obtain ⟨x,t,rfl⟩ := List.mem_map.mp k
    have y : mu x ≤ mu v := (List.single_le_sum (fun _ _ => Nat.zero_le _) (mu x) (List.mem_map_of_mem (f:=mu) t)).trans (parts_mass v)
    rw [piece] at b;split at b
    · obtain rfl := List.mem_singleton.mp b;exact y
    exact (ih b).trans ((log_mass x).trans y)

theorem atoms_mass (h : isDouble d = true) (m : a ∈ atoms d) : mu a + 2 ≤ mu d := by
  obtain ⟨v,t,k⟩ := mem_atoms.mp m
  exact (Nat.add_le_add_right (read_mass k) 2).trans (names_mass h t)
end R5ZBTZone
