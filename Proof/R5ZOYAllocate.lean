import R5ZOYFees

/-! §8.1 按当前同父目标取第一笔；§8.2 首次越过前额的实际槽。 -/
namespace R5Z.OY
variable {α : Type} [LinearOrder α] {A P T X Y V : List α} {a b : α}

theorem credit_tail (P : List α) (a : α) (X : List α) :
    credit P (a :: X) = credit P [a] ++ X := by
  induction P with
  | nil => rfl
  | cons b P ih => by_cases e : b < a <;> simp [credit,e,ih]

theorem credit_pos (P : List α) (a : α) : P < credit P [a] := by
  simpa using credit_strict P (List.nil_lt_cons a [])

theorem credit_eq_first (z : debit P T = a :: X) (l : P < T) (d : Desc T) :
    T = credit P [a] ++ X := by
  calc
    T = credit P (debit P T) := (credit_debit l.le d).symm
    _ = _ := by rw [z,credit_tail]

theorem below_first (z : debit P T = a :: X) (l : P < T) (d : Desc T)
    (p : Y ++ V = credit P [a]) (v : V ≠ []) : Y ≤ P := by
  induction P generalizing T Y with
  | nil =>
    cases Y with
    | nil => exact le_rfl
    | cons b Y =>
      have t := (List.cons.inj p).2
      exact (v (List.append_eq_nil_iff.mp t).2).elim
  | cons b P ih =>
    cases Y with
    | nil => exact le_of_not_gt (List.not_lt_nil _)
    | cons c Y =>
      cases T with
      | nil => exact (List.not_lt_nil _ l).elim
      | cons t T =>
        rcases List.cons_lt_cons_iff.mp l with e|⟨rfl,e⟩
        · rw [debit,if_neg e.ne] at z
          obtain ⟨rfl,rfl⟩ := List.cons.inj z
          rw [credit,if_pos e] at p
          exact (v (List.append_eq_nil_iff.mp (List.cons.inj p).2).2).elim
        rw [debit,if_pos rfl] at z
        rw [credit] at p
        split at p
        · exact (v (List.append_eq_nil_iff.mp (List.cons.inj p).2).2).elim
        obtain ⟨rfl,w⟩ := List.cons.inj p
        exact List.cons_le_cons c (ih z e d.tail w)

/-- 给定首件时，前额中留下的部分与同父后段无关。 -/
theorem kept (A : List α) (a : α) :
    ∃ Z, Z ≤ A ∧ ∀ W, credit A (a :: W) = Z ++ a :: W := by
  induction A with
  | nil => exact ⟨[],le_rfl,fun _ => rfl⟩
  | cons b A ih =>
    by_cases e : b < a
    · exact ⟨[],le_of_not_gt (List.not_lt_nil _),fun _ => by simp [credit,e]⟩
    obtain ⟨Z,z,t⟩ := ih
    exact ⟨b :: Z,List.cons_le_cons _ z,fun W => by simp [credit,e,t]⟩

theorem pre_le (Y V : List α) : Y ≤ Y ++ V := by
  induction Y with
  | nil => exact le_of_not_gt (List.not_lt_nil _)
  | cons a Y ih => exact List.cons_le_cons a ih

theorem crossing (start : A ≤ P) (target : T = credit A V)
    (z : debit P T = a :: X) (l : P < T) (d : Desc T) :
    ∃ Y, V = Y ++ a :: X ∧ credit A Y ≤ P ∧ credit A (Y ++ [a]) = credit P [a] := by
  cases V with
  | nil => rw [credit_nil] at target; exact (l.not_ge (target.trans_le start)).elim
  | cons b V =>
    obtain ⟨Z,k,t⟩ := kept A b
    obtain ⟨F,_,u⟩ := kept P a
    have eq : Z ++ b :: V = F ++ a :: X := by
      rw [← t,← target,← u,← z,credit_debit l.le d]
    have cut : ∃ Y, F = Z ++ Y ∧ b :: V = Y ++ a :: X := by
      rcases List.append_eq_append_iff.mp eq with w|⟨D,e,y⟩
      · exact w
      cases D with
      | nil => rw [List.append_nil] at e; exact ⟨[],by simp [e],y.symm⟩
      | cons c D =>
        have g := (List.cons.inj y).1
        subst c
        have h := credit_pos P a
        rw [u] at h
        apply False.elim
        apply h.not_ge
        refine le_trans ?_ (k.trans start)
        rw [e,show F ++ a :: D = F ++ [a] ++ D by simp]
        exact pre_le _ _
    obtain ⟨Y,rfl,w⟩ := cut
    refine ⟨Y,w,?_,?_⟩
    · cases Y with
      | nil => rwa [credit_nil]
      | cons c Y =>
        have e := (List.cons.inj w).1
        subst c
        rw [t]
        exact below_first z l d (by rw [u]) (List.cons_ne_nil _ _)
    · rw [u]
      cases Y with
      | nil =>
        have e := (List.cons.inj w).1
        subst b
        rw [List.nil_append,t,List.append_nil]
      | cons c Y =>
        have e := (List.cons.inj w).1
        subst c
        rw [List.cons_append,t,List.append_assoc,List.cons_append]

/-- 已归约的当前累计逐条右加。 -/
noncomputable def walk (P W : List α) := W.foldl (fun V a => credit V [a]) P

/-- 继承低位分支。输出逐行费用，遇到首次少付或目标用尽立即停。 -/
noncomputable def readOld (P T : List α) : List α → List (List α)
  | [] => []
  | c :: R => if T ≤ P then [] else
      if T < credit P [c] then [debit P T] else [c] :: readOld (credit P [c]) T R

theorem walk_ge (P Y : List α) : P ≤ walk P Y := by
  induction Y generalizing P with
  | nil => exact le_rfl
  | cons b Y ih => exact (credit_pos P b).le.trans (ih _)

theorem readOld_prefix (v : walk P Y ≤ T) (R : List α) :
    readOld P T (Y ++ R) = Y.map (fun a => [a]) ++ readOld (walk P Y) T R := by
  induction Y generalizing P with
  | nil => rfl
  | cons b Y ih =>
    change walk (credit P [b]) Y ≤ T at v
    have l := (walk_ge _ _).trans v
    rw [List.cons_append,readOld,if_neg ((credit_pos P b).trans_le l).not_ge,
      if_neg l.not_gt,ih v,List.map_cons,List.cons_append]
    rfl

theorem readOld_full (P Y R : List α) :
    readOld P (walk P Y) (Y ++ R) = Y.map (fun a => [a]) := by
  rw [readOld_prefix le_rfl]
  cases R <;> simp [readOld]

theorem readOld_short (e : b < a) (P Y R : List α) :
    readOld P (credit (walk P Y) [b]) (Y ++ a :: R) =
      Y.map (fun c => [c]) ++ [[b]] := by
  have lt := credit_pos (walk P Y) b
  rw [readOld_prefix lt.le,readOld,if_neg lt.not_ge,
    if_pos (credit_strict _ (show [b] < [a] from List.Lex.rel e)),debit_credit]


theorem reduce_desc (X : List α) : Desc (reduce X) := by
  induction X with
  | nil => simp [reduce,Desc]
  | cons b X ih => rw [reduce]; exact credit_desc (by simp [Desc]) ih

theorem reduce_fixed (p : Desc X) : reduce X = X := by
  simpa [reduce] using reduce_append p []

theorem credit_assoc (p : Desc P) (X Y : List α) :
    credit (credit P X) Y = credit P (credit X Y) := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    cases X with
    | nil => rw [credit_nil,nil_credit]
    | cons b X =>
      cases Y with
      | nil => rw [credit_nil,credit_nil]
      | cons c Y =>
        by_cases e : b < c
        · have t : credit (b :: X) (c :: Y) = c :: Y := by rw [credit,if_pos e]
          by_cases z : a < b
          · rw [credit,if_pos z,t,credit,if_pos (z.trans e)]
          rw [credit,if_neg z,credit,t]
          split
          · rw [credit,if_pos (by assumption)]
          rename_i g
          rw [credit,if_neg g,ih p.tail,t]
        have w : credit (b :: X) (c :: Y) = b :: credit X (c :: Y) := by
          rw [credit,if_neg e]
        by_cases z : a < b
        · rw [credit,if_pos z,w,credit,if_pos z]
        have h := (le_of_not_gt e).trans (le_of_not_gt z)
        rw [credit,if_neg z,credit,if_neg h.not_gt,ih p.tail,w]
        conv => rhs; rw [credit,if_neg z]

theorem walk_credit (p : Desc P) (X : List α) : walk P X = credit P (reduce X) := by
  induction X generalizing P with
  | nil => simp [walk,reduce]
  | cons b X ih =>
    change walk (credit P [b]) X = _
    rw [ih (credit_desc p (by simp [Desc])),credit_assoc p,reduce]

theorem reduce_split (X Y : List α) : reduce (X ++ Y) = credit (reduce X) (reduce Y) := by
  induction X with
  | nil => rfl
  | cons b X ih =>
    rw [List.cons_append,reduce,ih,reduce,credit_assoc (by simp [Desc])]

/-- 同父分组先行归约或统一逐笔右加，最终金额相同。 -/
theorem walk_groups (p : Desc P) (blocks : List (List α)) :
    walk P blocks.flatten = walk P (blocks.map reduce).flatten := by
  induction blocks generalizing P with
  | nil => rfl
  | cons X S ih =>
    rw [List.map_cons,List.flatten_cons,List.flatten_cons,walk_credit p,walk_credit p,
      reduce_split,reduce_split,reduce_fixed (reduce_desc X)]
    have z := ih (P := []) (by simp [Desc])
    rw [walk_credit (by simp [Desc]),walk_credit (by simp [Desc]),nil_credit,nil_credit] at z
    rw [z]


/-- 在相邻累计界之间，右加同一件会到达同一上端。 -/
theorem credit_interval (u : P ≤ X) (v : X < credit P [a]) :
    credit X [a] = credit P [a] := by
  induction P generalizing X with
  | nil =>
    cases X with
    | nil => rfl
    | cons b X =>
      have h := (List.cons_lt_cons_iff.mp v).resolve_right fun t => List.not_lt_nil _ t.2
      simp [credit,h]
  | cons b P ih =>
    cases X with
    | nil => exact ((List.nil_lt_cons _ _).not_ge u).elim
    | cons c X =>
      rw [credit] at v
      split at v
      · have h := (List.cons_lt_cons_iff.mp v).resolve_right fun t => List.not_lt_nil _ t.2
        rw [credit,if_pos h,credit,if_pos (by assumption)]
      rename_i z
      rcases consLe.mp u with e|⟨rfl,t⟩
      · exact (v.not_gt (List.Lex.rel e)).elim
      have h := ((List.cons_lt_cons_iff.mp v).resolve_left (lt_irrefl _)).2
      rw [credit,if_neg z,credit,if_neg z,ih t h]

/-- 由 (8.1) 直接计算任意实组当前游标的第一未读槽。 -/
theorem first_unread (p : Desc A) (d : Desc V) (w : A ≤ P) (t : P < walk A V) :
    ∃ Y a X, V = Y ++ a :: X ∧ walk A Y ≤ P ∧
      walk A (Y ++ [a]) = credit P [a] ∧ debit P (walk A V) = a :: X := by
  rw [walk_credit p,reduce_fixed d] at t ⊢
  have f := credit_desc p d
  cases e : debit P (credit A V) with
  | nil =>
    have u := credit_debit t.le f
    rw [e,credit_nil] at u
    exact (t.ne u).elim
  | cons a X =>
    obtain ⟨Y,w,u,z⟩ := crossing w rfl e t f
    rw [w] at d
    have q := (List.pairwise_append.mp d).1
    have r : Desc (Y ++ [a]) := List.pairwise_append.mpr
      ⟨q,by simp,fun b y c h => by
        obtain rfl := List.mem_singleton.mp h
        exact (List.pairwise_append.mp d).2.2 b y c List.mem_cons_self⟩
    exact ⟨Y,a,X,w,by rwa [walk_credit p,reduce_fixed q],by rwa [walk_credit p,reduce_fixed r],rfl⟩

end R5Z.OY
