import R5ZHZYMountainPath
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZHZYMountain
open OneY.Numeric OneY.Normalization
variable {m i j r u v p q t : ℕ}

theorem pref (w : Word) {a b : Word} (l : a < b) : w ++ a < w ++ b := by
  induction w with
  | nil => exact l
  | cons x w ih => exact List.cons_lt_cons_self.mpr ih

theorem dyn_strict (i : ℕ) (h : p < q) : dyn i p < dyn i q := by
  apply pref
  exact List.Lex.rel (by simpa [d,LetterHeight.atom_lt] using h : d p < d q)

theorem high_strict (i : ℕ) (h : r < u) : high i r < high i u := by
  apply pref
  induction u generalizing r with
  | zero => omega
  | succ u ih =>
    rw [List.replicate_succ]
    cases r with
    | zero => exact List.nil_lt_cons ..
    | succ r => rw [List.replicate_succ];exact List.cons_lt_cons_self.mpr (ih (by omega))

theorem low (h : i < j) (q : ℕ) (v : Word) : dyn i q < List.replicate j S ++ v := by
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le h
  rw [show j = i+(b+1) by omega,List.replicate_add,List.append_assoc,List.replicate_succ]
  apply pref
  exact List.Lex.rel (WithBot.coe_lt_coe.mpr
    (LetterHeight.atom_lt.mpr (.inr ⟨rfl,WithTop.coe_lt_top _⟩)) : d q < S)
theorem key_layer (h : i < j) (l : j ≤ m) : key m i p r < key m j q u := by
  rw [key,if_pos (h.trans_le l),key]
  split
  · exact low h _ _
  exact low (h.trans_le l) _ _

theorem key_shift (m i q r c x b : ℕ) :
    rename x c b (key m i q r) = key m i (move c x b q) r := by
  unfold key rename dyn high
  split <;> simp only [List.map_append,List.map_replicate,List.map_cons,List.map_nil] <;> rfl

theorem key_le (h : p ≤ q) (eq : i = m → u = r) (l : i ≤ m) :
    key m i p r ≤ key m i q u := by
  unfold key
  split
  · rcases h.eq_or_lt with e|lt
    · rw [e]
    exact (dyn_strict _ lt).le
  rw [eq (by omega)]

abbrev need (s : ZeroY.Expr) (m i r v : ℕ) := key m i (root s i r v) r

variable {s : ZeroY.Expr} {z : RootAddress}
theorem cheaper (h : Bad s z) (l : z.layer ≤ m) (a : i < z.layer ∨ i = z.layer ∧ r < z.row) :
    need s m i r (last s) < need s m z.layer z.row (last s) := by
  rcases a with hi|⟨rfl,lt⟩
  · exact key_layer hi l
  unfold need key
  split
  · exact dyn_strict _ (root_strict (control h) lt)
  exact high_strict _ lt

theorem allowed (pos : 0 < m) (h : Edge s i r v p) : Allowed v (need s m i r v) := by
  unfold need key
  split
  · exact .inl ⟨_,_,(root_le h).trans_lt (((graph s i).row r).parent_left h),rfl⟩
  exact .inr ⟨_,_,pos,rfl⟩
end R5ZHZYMountain
