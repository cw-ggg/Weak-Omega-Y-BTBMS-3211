import ScaleFinite

/-! §§7.3、8.1。同父非增归约、右加和取实余串。 -/
namespace R5Z.OY
noncomputable section
variable {α : Type} [LinearOrder α] {P Q X Y : List α} {a b : α}

def Desc (X : List α) : Prop := X.Pairwise (· ≥ ·)

noncomputable def credit : List α → List α → List α
  | [], X => X
  | a :: P, [] => a :: P
  | a :: P, b :: X => if a < b then b :: X else a :: credit P (b :: X)

noncomputable def debit : List α → List α → List α
  | [], Q => Q
  | _ :: _, [] => []
  | a :: P, b :: Q => if a = b then debit P Q else b :: Q

/-- 从右往左删去右侧有严格较大件的槽。 -/
noncomputable def reduce : List α → List α
  | [] => []
  | a :: P => credit [a] (reduce P)

@[simp] theorem credit_nil (P : List α) : credit P [] = P := by cases P <;> rfl
@[simp] theorem nil_credit (P : List α) : credit [] P = P := rfl
@[simp] theorem debit_nil (P : List α) : debit P [] = [] := by cases P <;> rfl
@[simp] theorem nil_debit (P : List α) : debit [] P = P := rfl

theorem credit_single (u : ∀ b ∈ X, b ≤ a) :
    credit [a] X = a :: X := by
  cases X with
  | nil => rfl
  | cons b X => simp [credit,not_lt.mpr (u b (by simp))]

theorem debit_credit (P X : List α) : debit P (credit P X) = X := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    cases X with
    | nil => simpa [debit] using ih
    | cons b X =>
      by_cases e : a < b
      · simp [credit,e,debit,e.ne]
      simp [credit,e,debit,ih]

theorem Desc.tail (d : Desc (a :: P)) : Desc P := (List.pairwise_cons.mp d).2

theorem Desc.le (d : Desc (a :: P)) (t : b ∈ P) : b ≤ a :=
  (List.pairwise_cons.mp d).1 b t

theorem credit_mem {c : α} (t : c ∈ credit P X) : c ∈ P ∨ c ∈ X := by
  induction P with
  | nil => exact .inr t
  | cons a P ih =>
    cases X with
    | nil => exact .inl t
    | cons b X =>
      rw [credit] at t
      split at t
      · exact .inr t
      rcases List.mem_cons.mp t with rfl|t
      · exact .inl List.mem_cons_self
      exact (ih t).imp_left (List.mem_cons_of_mem a)

theorem credit_desc (p : Desc P) (t : Desc X) : Desc (credit P X) := by
  induction P with
  | nil => exact t
  | cons a P ih =>
    cases X with
    | nil => exact p
    | cons b X =>
      rw [credit]
      split
      · exact t
      rename_i e
      refine List.pairwise_cons.mpr ⟨?_,ih p.tail⟩
      intro c z
      rcases credit_mem z with u|u
      · exact p.le u
      rcases List.mem_cons.mp u with rfl|u
      · exact le_of_not_gt e
      exact (t.le u).trans (le_of_not_gt e)

theorem reduce_append (p : Desc P) (X : List α) : reduce (P ++ X) = credit P (reduce X) := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    rw [List.cons_append,reduce,ih p.tail]
    generalize reduce X = Y
    cases Y with
    | nil => rw [credit_nil,credit_nil,credit_single (fun _ z => p.le z)]
    | cons b Y =>
      by_cases e : a < b
      · have u : credit P (b :: Y) = b :: Y := by
          cases P with
          | nil => rfl
          | cons c P => simp [credit,(p.le (b := c) List.mem_cons_self).trans_lt e]
        rw [u]
        simp [credit,e]
      cases P with
      | nil => rfl
      | cons c P =>
        have t := (p.le (b := c) List.mem_cons_self).not_gt
        by_cases u : c < b <;> simp [credit,u,e,t]

theorem consLe : a :: X ≤ b :: Y ↔ a < b ∨ a = b ∧ X ≤ Y := by
  rw [le_iff_lt_or_eq,List.cons_lt_cons_iff,List.cons.injEq,le_iff_lt_or_eq (a := X)]
  exact or_assoc.trans (or_congr_right and_or_left.symm)

theorem credit_debit (u : P ≤ Q) (q : Desc Q) : credit P (debit P Q) = Q := by
  induction P generalizing Q with
  | nil => rfl
  | cons a P ih =>
    cases Q with
    | nil => exact ((List.nil_lt_cons _ _).not_ge u).elim
    | cons b Q =>
      rcases consLe.mp u with e|⟨rfl,w⟩
      · simp [debit,e.ne,credit,e]
      rw [debit,if_pos rfl]
      have z := ih w q.tail
      cases t : debit P Q with
      | nil => rw [t,credit_nil] at z; rw [credit_nil,z]
      | cons c X =>
        rw [t] at z
        have ca : c ≤ a := by
          apply q.le
          rw [← z]
          clear w ih t z q u
          induction P with
          | nil => exact List.mem_cons_self
          | cons d P ih =>
            rw [credit]
            split
            · exact List.mem_cons_self
            exact List.mem_cons_of_mem _ ih
        rw [credit,if_neg ca.not_gt,z]

theorem debit_desc (p : Desc Q) (P : List α) : Desc (debit P Q) := by
  induction P generalizing Q with
  | nil => exact p
  | cons a P ih =>
    cases Q with
    | nil => exact p
    | cons b Q =>
      rw [debit]
      split
      · exact ih p.tail
      exact p

theorem credit_strict (P : List α) : StrictMono (credit P) := by
  induction P with
  | nil => exact strictMono_id
  | cons a P ih =>
    intro X Y l
    cases Y with
    | nil => exact (List.not_lt_nil _ l).elim
    | cons b Y =>
      conv => rhs; rw [credit]
      cases X with
      | nil =>
        rw [credit_nil]
        split
        · exact List.Lex.rel (by assumption)
        exact List.Lex.cons (by simpa using ih l)
      | cons c X =>
        conv => lhs; rw [credit]
        by_cases e : a < b
        · rw [if_pos e]
          split
          · exact l
          exact List.Lex.rel e
        have cb : c ≤ b := (List.cons_lt_cons_iff.mp l).elim le_of_lt (fun t => t.1.le)
        rw [if_neg e,if_neg (fun w => e (w.trans_le cb))]
        exact List.Lex.cons (ih l)

theorem debit_lt_iff (p : P ≤ X) (q : P ≤ Y) (u : Desc X) (v : Desc Y) :
    debit P X < debit P Y ↔ X < Y := by
  rw [← (credit_strict P).lt_iff_lt,credit_debit p u,credit_debit q v]

end
end R5Z.OY
