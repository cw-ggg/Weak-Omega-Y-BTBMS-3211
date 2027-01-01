import R5ZOYFees

/-! §7.3 式 (7.2) 的带父截断。字为连续双宿主数及剩余私价，空尾为 ⊥。 -/
namespace R5Z.OY
noncomputable section
namespace Projection

abbrev Letter (α : Type) := Lex (ℕ × α)
abbrev Slot (α : Type) := Lex (ℕ × Letter α)
variable {α : Type} [LinearOrder α] [OrderBot α] {a b : Letter α} {u v : Slot α}

def pureFee (k : ℕ) : Letter α := toLex (k,⊥)

def mark (m : ℕ) (a : Letter α) : Slot α := toLex (m,a)

omit [OrderBot α] in
theorem mark_strict (m : ℕ) : StrictMono (mark (α := α) m) :=
  fun _ _ h => Prod.Lex.right _ h

variable (K : α)

def hit (a : Letter α) : Prop := K ≤ (ofLex a).2
instance hitDecidable (a : Letter α) : Decidable (hit K a) := inferInstanceAs (Decidable (K ≤ (ofLex a).2))

def up (a : Letter α) : Letter α :=
  if hit K a then pureFee ((ofLex a).1 + 1) else a

theorem up_ge (a : Letter α) : a ≤ up K a := by
  unfold up
  split
  · exact Prod.Lex.le_iff.mpr (.inl (Nat.lt_succ_self _))
  exact le_rfl

theorem up_mono : Monotone (up K) := by
  intro a b e
  by_cases p : hit K a
  · rw [up,if_pos p]
    rcases Prod.Lex.le_iff.mp e with l|⟨l,t⟩
    · refine le_trans ?_ (up_ge K b)
      apply Prod.Lex.le_iff.mpr
      exact (Nat.succ_le_of_lt l).eq_or_lt.elim (fun eq => .inr ⟨eq,bot_le⟩) Or.inl
    have hb : hit K b := le_trans p t
    rw [up,if_pos hb,l]
  rw [up,if_neg p]
  exact e.trans (up_ge K b)

def bill (K : α) (u : Slot α) := mark (ofLex u).1 (up K (ofLex u).2)

theorem bill_ge (u : Slot α) : u ≤ bill K u :=
  Prod.Lex.le_iff.mpr (.inr ⟨rfl,up_ge K _⟩)

theorem bill_mono : Monotone (bill K) := by
  intro u v t
  rcases Prod.Lex.le_iff.mp t with y|⟨e,w⟩
  · exact Prod.Lex.le_iff.mpr (.inl y)
  exact Prod.Lex.le_iff.mpr (.inr ⟨e,up_mono K w⟩)

/-- 正文的 `∂ᵢ`，第一次本名触界才上取并停止。 -/
noncomputable def cutTail : List (Slot α) → List (Slot α)
  | [] => []
  | u :: U => bill K u :: if hit K (ofLex u).2 then [] else cutTail U

theorem nilLe {β : Type} [LinearOrder β] (X : List β) : [] ≤ X :=
  le_of_not_gt (List.not_lt_nil X)

theorem cutTail_mono : Monotone (cutTail K) := by
  intro U V e
  induction U generalizing V with
  | nil => exact nilLe _
  | cons u U ih =>
    cases V with
    | nil => exact ((List.nil_lt_cons _ _).not_ge e).elim
    | cons v V =>
      rw [cutTail,cutTail,consLe]
      rcases consLe.mp e with t|⟨rfl,t⟩
      · by_cases h : hit K (ofLex u).2
        · rw [if_pos h]
          exact (bill_mono K t.le).eq_or_lt.elim (fun w => .inr ⟨w,nilLe _⟩) Or.inl
        have eq : bill K u = u := by simp [bill,mark,up,h]
        exact .inl (eq.trans_lt (t.trans_le (bill_ge K v)))
      right
      refine ⟨rfl,?_⟩
      split
      · exact le_rfl
      exact ih t

/-- 中间段的实际形状。未到本名的第一件不能再有同父续笔。 -/
def Allowed : List (Letter α) → Prop
  | [] => False
  | a :: X => X = [] ∨ hit K a

/-- 单件且未达本名时转交。其它情形按 ℓ 结清，包括表外的纯字多笔。 -/
def middle (m : ℕ) (X : List (Letter α)) (D : List (Slot α)) : List (Slot α) :=
  match X with
  | [] => []
  | a :: T => if T = [] ∧ ¬ hit K a then mark m a :: cutTail K D
    else [mark m (pureFee ((ofLex a).1 + if (ofLex a).2 = ⊥ then 0 else 1))]

variable {K} {m d : ℕ} {P X Y Q : List (Letter α)} {D T : List (Slot α)}

theorem middle_cons (k : ⊥ < K) (u : Allowed K (a :: X)) :
    middle K m (a :: X) D = cutTail K (mark m a :: D) := by
  by_cases p : hit K a
  · have e : (ofLex a).2 ≠ ⊥ := (k.trans_le p).ne'
    simp [middle,cutTail,bill,mark,up,p,e]
  have t : X = [] := Or.resolve_right u p
  simp [middle,cutTail,bill,mark,up,p,t]

theorem middle_mono (k : ⊥ < K) (u : Allowed K X) (v : Allowed K Y)
    (e : X < Y ∨ X = Y ∧ D ≤ T) : middle K m X D ≤ middle K m Y T := by
  cases X with
  | nil => exact nilLe _
  | cons a X =>
    cases Y with
    | nil => exact False.elim v
    | cons b Y =>
      rw [middle_cons k u,middle_cons k v]
      rcases e with e|⟨h,t⟩
      · rcases List.cons_lt_cons_iff.mp e with l|⟨rfl,l⟩
        · exact cutTail_mono K (consLe.mpr (.inl (mark_strict m l)))
        have p : hit K a := Or.resolve_left v fun h => List.not_lt_nil X (h ▸ l)
        simp [cutTail,mark,p]
      have t' := (List.cons.inj h).1
      subst b
      exact cutTail_mono K (List.cons_le_cons _ t)

/-- 真实中段的两项约束。最高整次取等以后不再转交。 -/
def Shape (K : α) (P : List (Letter α)) (d : ℕ) (Q : List (Letter α))
    (D : List (Slot α)) : Prop :=
  Desc Q ∧ (P < Q → Q ≤ credit P [pureFee d] → Allowed K (debit P Q)) ∧
  (Q = credit P [pureFee d] → D = [])

def project (K : α) (P : List (Letter α)) (d m : ℕ) (Q : List (Letter α))
    (D : List (Slot α)) : List (Slot α) :=
  if Q ≤ P then [mark m (pureFee 0)]
  else if credit P [pureFee d] < Q then [mark m (pureFee d)]
  else middle K m (debit P Q) D

theorem pure_min (a : Letter α) : pureFee 0 ≤ a := by
  apply Prod.Lex.le_iff.mpr
  exact (Nat.zero_le (ofLex a).1).eq_or_lt.elim (fun e => .inr ⟨e,bot_le⟩) Or.inl

theorem middle_pure (k : ⊥ < K) : middle K m [pureFee d] [] = [mark m (pureFee d)] := by
  have t : ¬ hit K (pureFee d) := k.not_ge
  simp [middle,t,cutTail]

theorem project_floor (k : ⊥ < K) (s : Shape K P d Q D) :
    [mark m (pureFee 0)] ≤ project K P d m Q D := by
  unfold project
  split
  · exact le_rfl
  rename_i p
  split
  · exact consLe.mpr (((mark_strict m).monotone (pure_min _)).eq_or_lt.elim
      (fun e => .inr ⟨e,le_rfl⟩) Or.inl)
  rename_i q
  have u := s.2.1 (lt_of_not_ge p) (le_of_not_gt q)
  rw [← middle_pure k (d := 0)]
  apply middle_mono k (show Allowed K [pureFee 0] from Or.inl rfl) u
  cases e : debit P Q with
  | nil => rw [e] at u; exact False.elim u
  | cons b Y =>
    have l : [pureFee 0] ≤ b :: Y := consLe.mpr
      ((pure_min b).eq_or_lt.elim (fun t => .inr ⟨t,nilLe _⟩) Or.inl)
    exact l.eq_or_lt.elim (fun t => .inr ⟨t,nilLe _⟩) Or.inl

theorem project_ceiling (k : ⊥ < K) (s : Shape K P d Q D) :
    project K P d m Q D ≤ [mark m (pureFee d)] := by
  unfold project
  split
  · exact consLe.mpr (((mark_strict m).monotone (pure_min _)).eq_or_lt.elim
      (fun e => .inr ⟨e,le_rfl⟩) Or.inl)
  rename_i p
  split
  · exact le_rfl
  rename_i q
  have u := s.2.1 (lt_of_not_ge p) (le_of_not_gt q)
  rw [← middle_pure k]
  apply middle_mono k u (show Allowed K [pureFee d] from Or.inl rfl)
  have e := credit_debit (le_of_lt (lt_of_not_ge p)) s.1
  rcases (le_of_not_gt q).eq_or_lt with t|t
  · exact .inr ⟨(credit_strict P).injective (e.trans t),(s.2.2 t).le⟩
  exact .inl ((credit_strict P).lt_iff_lt.mp (e.trans_lt t))

/-- 两列先比第一同父段，段相等再比其余实父。 -/
theorem project_mono (k : ⊥ < K) (u : Shape K P d X D) (v : Shape K P d Y T)
    (l : X < Y ∨ X = Y ∧ D ≤ T) : project K P d m X D ≤ project K P d m Y T := by
  have xy := l.elim le_of_lt (fun t => t.1.le)
  by_cases p : X ≤ P
  · rw [project,if_pos p]
    exact project_floor k v
  by_cases q : credit P [pureFee d] < Y
  · conv => rhs; rw [project,if_neg (fun e => p (xy.trans e)),if_pos q]
    exact project_ceiling k u
  have r := (lt_of_not_ge p).trans_le xy
  have t := xy.trans (le_of_not_gt q)
  rw [project,if_neg p,if_neg t.not_gt,project,if_neg r.not_ge,if_neg q]
  apply middle_mono k (u.2.1 (lt_of_not_ge p) t) (v.2.1 r (le_of_not_gt q))
  exact l.imp ((debit_lt_iff (lt_of_not_ge p).le r.le u.1 v.1).mpr)
    (fun z => ⟨congrArg (debit P) z.1,z.2⟩)

/-- 放宽到任意物理串会反序。不是合法真行的反例。 -/
theorem pure_repeat_reverses (k : ⊥ < K) (m r : ℕ) (a : Letter α) :
    [pureFee (α := α) 0] < [pureFee 0,pureFee 0] ∧
    project K [] 1 m [pureFee 0,pureFee 0] [] < project K [] 1 m [pureFee 0] [mark r a] := by
  have lt : (pureFee (α := α) 0) < pureFee 1 := Prod.Lex.left _ _ Nat.zero_lt_one
  have e : ¬ [pureFee (α := α) 1] < [pureFee 0,pureFee 0] := not_lt_of_ge (le_of_lt (List.Lex.rel lt))
  have f : ¬ [pureFee (α := α) 1] < [pureFee 0] := not_lt_of_ge (le_of_lt (List.Lex.rel lt))
  refine ⟨List.Lex.cons (List.nil_lt_cons _ _),?_⟩
  rw [project,if_neg (List.nil_lt_cons _ _).not_ge,nil_credit,if_neg e,nil_debit,
    project,if_neg (List.nil_lt_cons _ _).not_ge,nil_credit,if_neg f,nil_debit]
  simp [middle,pureFee,hit,k.not_ge,cutTail]

end Projection
end
end R5Z.OY
