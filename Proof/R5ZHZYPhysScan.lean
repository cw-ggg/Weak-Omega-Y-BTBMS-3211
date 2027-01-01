import R5ZHZYPhysDefs

/-! 双指针扫描保留配额。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5ZHZYPhys
open BTBMS BTBMS.Scan BTBMS.Closure

variable {m b : ℕ} {x y : Key} {xs ys : List Key}

theorem bare_le (x : Key) : (Tree.empty : Key) ≤ x := by
  obtain ⟨l⟩ := x
  show keyCmp .empty _ ≠ .gt
  cases l <;> simp [keyCmp,Tree.empty,Tree.cmp,Tree.cmpCols]

theorem bare_lt : (Tree.empty : Key) < cap := by rfl

theorem rel_S (j : ℕ) : relKey j (S j) = cap := by
  simp [S,cap,relKey,Tree.map,Tree.mapCols,Tree.mapCol,Tree.empty]

theorem Fits.zero : Fits 0 b xs ↔ xs.length ≤ b ∧ ∀ z ∈ xs, z = .empty := by
  cases xs <;> simp [Fits,and_left_comm]

theorem Fits.bare : Fits 0 b (x::xs) ↔ x = .empty ∧ 0 < b ∧ Fits 0 (b-1) xs := by
  rw [Fits,Fits.zero,if_pos rfl]
  by_cases h : xs.length < b
  · simp [h,show 0 < b by omega,show xs.length ≤ b-1 by omega]
  simp [h]; omega

theorem Fits.low (hl : x < cap) : Fits (m+1) b (x::xs) ↔ Fits (m+1) b xs := by
  simp [Fits,hl.ne,hl.le]

theorem Fits.full : Fits (m+1) b (cap::xs) ↔ Fits m b xs := by simp [Fits]

theorem Fits.head (h : Fits m b (x::xs)) : x ≤ cap := by
  cases m with
  | zero => rw [(bare.mp h).1]; exact bare_lt.le
  | succ m => rw [Fits,if_neg (Nat.succ_ne_zero m)] at h; exact h.1

theorem Fits.le (h : Fits m b xs) : ∀ z ∈ xs, z ≤ cap := by
  induction xs generalizing m with
  | nil => simp
  | cons a l ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.head
    cases m with
    | zero => rw [(zero.mp h).2 z (List.mem_cons_of_mem a hz)]; exact bare_lt.le
    | succ m => rw [Fits,if_neg (Nat.succ_ne_zero m)] at h; exact ih h.2 z hz

theorem Fits.init (h : Fits m b (xs ++ ys)) : Fits m b xs := by
  induction xs generalizing m with
  | nil => simp [Fits]
  | cons x xs ih =>
    cases m with
    | zero =>
      rw [zero] at h ⊢
      exact ⟨le_trans (by simp) h.1, fun z hz => h.2 z (List.mem_append_left _ hz)⟩
    | succ m =>
      rw [List.cons_append,Fits,if_neg (Nat.succ_ne_zero m)] at h
      rw [Fits,if_neg (Nat.succ_ne_zero m)]
      exact ⟨h.1,ih h.2⟩

theorem Fits.lower (h : Fits m b (xs ++ [x])) (l : y ≤ x) : Fits m b (xs ++ [y]) := by
  induction xs generalizing m with
  | nil =>
    cases m with
    | zero =>
      rw [zero] at h ⊢
      have e : y = .empty := le_antisymm (l.trans (h.2 x (by simp)).le) (bare_le _)
      simpa [e] using h.1
    | succ m => simp [Fits,l.trans h.head]
  | cons a xs ih =>
    cases m with
    | zero =>
      rw [zero] at h ⊢
      refine ⟨by simpa using h.1,fun z hz => ?_⟩
      rcases List.mem_append.mp hz with hz | hz
      · exact h.2 _ (List.mem_append_left _ hz)
      rw [List.mem_singleton.mp hz]
      exact le_antisymm (l.trans (h.2 x (by simp)).le) (bare_le _)
    | succ m =>
      rw [List.cons_append,Fits,if_neg (Nat.succ_ne_zero m)] at h ⊢
      exact ⟨h.1,ih h.2⟩

theorem Fits.copies (h : Fits m b (xs ++ [x])) (l : y < x) (n : ℕ) :
    Fits m b (xs ++ List.replicate n y) := by
  induction xs generalizing m with
  | nil =>
    cases m with
    | zero => exact ((not_lt_of_ge (bare_le y)) (l.trans_le ((zero.mp h).2 x (by simp)).le)).elim
    | succ m =>
      rw [List.nil_append]
      induction n with
      | zero => simp [Fits]
      | succ n ih => rw [List.replicate_succ,low (l.trans_le h.head)]; exact ih
  | cons a xs ih =>
    cases m with
    | zero =>
      have hx := (zero.mp h).2 x (by simp)
      exact ((not_lt_of_ge (bare_le y)) (l.trans_le hx.le)).elim
    | succ m =>
      rw [List.cons_append,Fits,if_neg (Nat.succ_ne_zero m)] at h ⊢
      exact ⟨h.1,ih h.2⟩

/-- 单指针前进只可能跳过非最大头。相同的最大头同时扣一次配额，
    配额用尽后只能同时扣裸尾长度。 -/
theorem Fits.seam (hx : Fits m b xs) (hy : Fits m b ys) :
    Fits m b (ys ++ xs.drop (cursor xs ys)) := by
  induction xs, ys using cursor.induct generalizing m b with
  | case1 ys => simpa [cursor] using hy
  | case2 x xs => simpa [cursor] using hx
  | case3 x xs y ys l ih =>
    cases m with
    | zero => rw [(bare.mp hx).1,(bare.mp hy).1] at l; exact (lt_irrefl _ l).elim
    | succ m =>
      rw [cursor,if_pos l,List.drop_succ_cons]
      exact ih ((low (l.trans_le hy.head)).mp hx) hy
  | case4 xs x ys h ih =>
    rw [cursor,if_neg h,if_pos rfl,List.drop_succ_cons,List.cons_append]
    cases m with
    | zero =>
      rw [bare] at hx hy ⊢
      exact ⟨hx.1,hx.2.1,ih hx.2.2 hy.2.2⟩
    | succ m =>
      rw [Fits,if_neg (Nat.succ_ne_zero m)] at hx hy ⊢
      exact ⟨hx.1,ih hx.2 hy.2⟩
  | case5 x xs y ys h e ih =>
    have l : y < x := lt_of_le_of_ne (not_lt.mp h) (Ne.symm e)
    cases m with
    | zero => rw [(bare.mp hx).1,(bare.mp hy).1] at l; exact (lt_irrefl _ l).elim
    | succ m =>
      rw [cursor,if_neg h,if_neg e,List.cons_append]
      rw [low (l.trans_le hx.head)] at hy ⊢
      exact ih hx hy

theorem root_appending_start {r t : ℕ} {T Q : Column}
    (ht : Fits m b (letters r T)) (hq : Fits m b (letters t Q)) :
    Fits m b (letters t Q ++ letters r (T.drop (rootAppendingStart T r (Q ++ [(r,.empty)]) t))) := by
  rw [rootAppendingStart,List.dropLast_concat,cursor_eq_scanCount]
  unfold letters
  rw [List.map_drop]
  exact ht.seam hq
end R5ZHZYPhys
