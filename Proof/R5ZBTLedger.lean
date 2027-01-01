import BTBMS.Plan.U2

/-! 按实列保留所有槽父与相对价。余串按整列累计读取，横跨换父点。 -/
set_option autoImplicit false
namespace R5Z.BT
open BTBMS BTBMS.Scan

abbrev Row (α : Type) := List (ℕ × α)

def priceRow (x : ℕ) (c : Column) : Row Key := c.map fun a => (a.1, relKey x a.2)

variable {α : Type} [LinearOrder α]

def keys (c : Row α) := c.map Prod.snd

def amount (c : Row α) := nu (keys c)

def pos (c : Row α) (s : List α) := cursor (keys c) s

def rest (c : Row α) (s : List α) : Row α := c.drop (pos c s)

def g (c : Row α) (s : List α) := (rest c s).head?.map Prod.fst

/-- 在非空累计恰好相等时，非严格查询回看刚刚跳过的一笔。 -/
def hit (c : Row α) (s : List α) : Prop := cutQuery (keys c) (pos c s) = s

instance (c : Row α) (s : List α) : Decidable (hit c s) := by unfold hit; infer_instance

def f (c : Row α) (s : List α) : Option ℕ :=
  if hit c s then (c[pos c s - 1]?).map Prod.fst else g c s

def bill (x : ℕ) (s : List α) : Row α := s.map fun h => (x,h)

def reply (x : ℕ) (c : Row α) (s : List α) : Row α := bill x s ++ rest c s

omit [LinearOrder α] in
@[simp] theorem keys_append (a b : Row α) : keys (a ++ b) = keys a ++ keys b := List.map_append

omit [LinearOrder α] in
@[simp] theorem keys_bill (x : ℕ) (s : List α) : keys (bill x s) = s := by
  simp [keys,bill,Function.comp_def]

omit [LinearOrder α] in
@[simp] theorem keys_drop (a : Row α) (n : ℕ) : keys (a.drop n) = (keys a).drop n := by
  simp [keys,List.map_drop]

omit [LinearOrder α] in
@[simp] theorem keys_length (a : Row α) : (keys a).length = a.length := List.length_map _

/-- 原版展开的双游标就是此处的删槽数，允许查询列未归约。 -/
theorem root_start (c d : Column) (x y : ℕ) :
    rootAppendingStart c x d y = pos (priceRow x c) (amount (priceRow y d.dropLast)) := by
  rw [pos,amount,cursor_nu,rootAppendingStart,cursor_eq_scanCount]
  simp [priceRow,keys,Function.comp_def]

/-- 对任意带父前段，实余列接回后，较高询问的下标只差前段长度。 -/
theorem cursor_rebase (c d : Row α) {t : List α} (ht : Noninc t) (h : amount d ≤ t) :
    pos (d ++ rest c (amount d)) t = d.length + (pos c t - pos c (amount d)) := by
  have hs : Noninc (amount d) := nu_noninc _
  obtain ⟨lo, hi⟩ := cursor_spec (keys c) (amount d) hs
  have a := (Closure.head_cursor (keys d) (keys c) (cursor_le_length _ _) lo hi ht).2 h
  rw [pos,keys_append,rest,keys_drop]
  rw [keys_length] at a
  exact a.2

/-- 主稿 (6.6)，前段中原有的换父与被吸收槽都不必删除。 -/
theorem rest_rebase (c d : Row α) {t : List α} (ht : Noninc t) (h : amount d ≤ t) :
    rest (d ++ rest c (amount d)) t = rest c t := by
  have le : pos c (amount d) ≤ pos c t := cursor_mono _ (nu_noninc _) ht h
  rw [rest,cursor_rebase c d ht h,List.drop_length_add_append,
     rest,List.drop_drop,Nat.add_sub_of_le le]
  rfl

theorem rest_match (c z : Row α) {s t : List α} (hs : Noninc s) (ht : Noninc t)
    (h : s ≤ t) (he : rest z s = rest c s) : rest z t = rest c t := by
  let b := bill 0 s
  have hb : amount b = s := by rw [amount,keys_bill,nu_of_noninc hs]
  have a := rest_rebase z b ht (hb.le.trans h)
  have a' := rest_rebase c b ht (hb.le.trans h)
  rw [hb,he] at a
  rw [hb] at a'
  exact a.symm.trans a'

/-- 在前段末端精确命中。 -/
theorem pos_amount (a b : Row α) : pos (a ++ b) (amount a) = a.length := by
  rw [pos,keys_append]
  apply cursor_unique (nu_noninc _)
  · simp
  · simp [cutQuery]
  · intro h
    have lt := cutQuery_lt_succ _ h
    rw [cutQuery,List.take_left' (keys_length a)] at lt
    exact lt

theorem hit_amount (a b : Row α) : hit (a ++ b) (amount a) := by
  rw [hit,pos_amount,cutQuery,keys_append]
  rw [List.take_left' (keys_length a)]
  rfl

omit [LinearOrder α] in
theorem bill_at (x : ℕ) (s : List α) (r : Row α) {i : ℕ} (hi : i < s.length) :
    ((bill x s ++ r)[i]?).map Prod.fst = some x := by
  rw [List.getElem?_append_left (by simpa [bill] using hi),bill,List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

theorem pos_low (x : ℕ) (c : Row α) {s t : List α} (hs : Noninc s) (ht : Noninc t)
    (h : t < s) : pos (reply x c s) t < s.length := by
  have hh : amount (bill x s) = s := by rw [amount,keys_bill,nu_of_noninc hs]
  have L := (cursor_spec (keys (reply x c s)) t ht).1
  by_contra! e
  have p : pos (reply x c s) s ≤ pos (reply x c s) t := by
    have u := pos_amount (bill x s) (rest c s)
    rw [hh,bill,List.length_map] at u
    rw [reply,bill,u]; exact e
  have u := hit_amount (bill x s) (rest c s)
  rw [hh] at u
  exact (not_le.mpr h) ((show s ≤ cutQuery (keys (reply x c s)) (pos (reply x c s) s) from
    Eq.le (Eq.symm u)).trans ((cutQuery_mono _ p).trans L))

theorem g_reply (x : ℕ) (c : Row α) {s t : List α} (hs : Noninc s) (ht : Noninc t) :
    g (reply x c s) t = if t < s then some x else g c t := by
  split_ifs with h
  · rw [g,rest,List.head?_drop]; exact bill_at x s _ (pos_low x c hs ht h)
  · have e : amount (bill x s) = s := by rw [amount,keys_bill,nu_of_noninc hs]
    have r := rest_rebase c (bill x s) ht (e.le.trans (not_lt.mp h))
    rw [e] at r
    rw [g,reply,r]; rfl

theorem f_reply_le (x : ℕ) (c : Row α) {s t : List α} (hs : Noninc s) (ht : Noninc t)
    (ne : t ≠ []) (h : t ≤ s) : f (reply x c s) t = some x := by
  rcases h.eq_or_lt with rfl | lt
  · have e : amount (bill x t) = t := by rw [amount,keys_bill,nu_of_noninc hs]
    have a := hit_amount (bill x t) (rest c t)
    have p := pos_amount (bill x t) (rest c t)
    rw [e] at a p
    rw [f,reply,if_pos a,p]
    apply bill_at
    simp only [bill,List.length_map]
    have := List.length_pos_iff.mpr ne
    omega
  · rw [f]
    split
    · apply bill_at
      have := pos_low x c hs ht lt
      omega
    · rw [g_reply x c hs ht,if_pos lt]

/-- 在基额之上，实际命中的槽及其原父也随余串一起保留。 -/
theorem past_rebase (c d : Row α) {t : List α} (ht : Noninc t) (h : amount d < t) :
    let z := d ++ rest c (amount d)
    (hit z t ↔ hit c t) ∧ (hit c t → z[pos z t - 1]? = c[pos c t - 1]?) := by
  let s := amount d
  have hs : Noninc s := nu_noninc _
  have le : pos c s ≤ pos c t := cursor_mono _ hs ht h.le
  have p := cursor_rebase c d ht h.le
  have L : pos c t ≤ (keys c).length := cursor_le_length _ _
  have B := cursor_spec (keys c) s hs
  dsimp only
  rcases le.eq_or_lt with e | e
  · have no : ¬ hit c t := by
      intro H
      have a : cutQuery (keys c) (pos c s) ≤ s := B.1
      rw [e,show cutQuery (keys c) (pos c t) = t from H] at a
      exact (not_le.mpr h) a
    have no' : ¬ hit (d ++ rest c s) t := by
      intro H
      change pos (d ++ rest c s) t = d.length + (pos c t - pos c s) at p
      rw [e,Nat.sub_self,Nat.add_zero] at p
      rw [hit,p,keys_append,cutQuery,List.take_left' (keys_length d)] at H
      exact h.ne H
    exact ⟨iff_of_false no' no,fun a => (no a).elim⟩
  · change pos (d ++ rest c s) t = d.length + (pos c t - pos c s) at p
    constructor
    · rw [hit,hit,p,keys_append,rest,keys_drop,cutQuery,← keys_length d,List.take_append,
        List.take_of_length_le (by omega),Nat.add_sub_cancel_left,← nu_append_nu]
      have r := Closure.reset_nu (keys c) s (c := pos c s) (by omega) hs B.1 (B.2 (by
        change pos c s < (keys c).length; omega)) (v := pos c t - pos c s) (by omega) (by omega)
      rw [Nat.add_sub_of_le e.le] at r
      exact iff_of_eq (congrArg (· = t) r)
    · intro _
      rw [p,List.getElem?_append_right (by omega),rest,List.getElem?_drop]
      congr 1
      unfold s at *
      omega

theorem f_reply (x : ℕ) (c : Row α) {s t : List α} (hs : Noninc s) (ht : Noninc t)
    (ne : t ≠ []) : f (reply x c s) t = if t ≤ s then some x else f c t := by
  split_ifs with h
  · exact f_reply_le x c hs ht ne h
  · have lt := lt_of_not_ge h
    have e : amount (bill x s) = s := by rw [amount,keys_bill,nu_of_noninc hs]
    have a := past_rebase c (bill x s) ht (e.le.trans_lt lt)
    rw [e] at a
    simp only [f,reply,a.1]
    split
    · rename_i H; rw [a.2 H]
    · exact (g_reply x c hs ht).trans (if_neg (not_lt_of_ge lt.le))

/-- 复制前段中幸存的定价及整个实余列均有真实槽来源。 -/
theorem copied_slots (c : Row α) (x : ℕ) (i : ℕ) (hi : i ≤ c.length) :
    (keys (reply x c (cutQuery (keys c) i))).Sublist (keys c) := by
  have r : pos c (cutQuery (keys c) i) = i := by
    apply cursor_unique (cutQuery_noninc _ _) (by simpa using hi) le_rfl
    exact fun h => cutQuery_lt_succ _ h
  rw [reply,keys_append,keys_bill,rest,r,keys_drop,cutQuery]
  have a := (Closure.nu_sublist ((keys c).take i)).append (List.Sublist.refl ((keys c).drop i))
  rw [List.take_append_drop] at a
  exact a

end R5Z.BT
