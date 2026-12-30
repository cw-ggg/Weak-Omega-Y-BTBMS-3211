import R5EpsWeak
/-! 普通码外层复制时，首个新增列若越过单裸头 1，则其后各列也越过。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Global.Layers.Eps
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (code bare duo child)
open R5WReselectReview (Cut)
variable {a b u : Expr} {d c : Column} {p n : ℕ} {x z : Cut}

def High (c : Column) := c ≠ .nil ∧ c ≠ bare 1

def Dense (t : List Column) := ∀ c ∈ t, High c

def DeepB (x : Cut) := Ordinary.Clean x ∧ Dense (code x).columns.tail

theorem high_iff : High c ↔ c.entries ≠ [] ∧ c.entries ≠ [(1,.nil)] := by
  exact and_congr (not_congr ⟨fun e => by rw [e];rfl,fun h => column_eq h⟩)
    (not_congr ⟨fun e => by rw [e];rfl,fun h => column_eq h⟩)


def GoodE (xs : List Entry) := xs ≠ [] ∧ xs ≠ [(1,.nil)]

theorem raised_high (n : ℕ) (f : ℕ → ℕ) (z' : ∀ v, f v = 1 → v = 1)
    (xs : List Entry) (h : GoodE xs) : GoodE (xs.map fun v => (f v.1,raise p n v.2)) := by
  cases xs with
  | nil => exact (h.1 rfl).elim
  | cons a xs =>
    obtain ⟨j,y⟩ := a
    refine ⟨by simp,?_⟩
    cases xs with
    | cons => simp
    | nil =>
      cases y with
      | snoc => simp [raise]
      | nil => simp [show f j ≠ 1 from fun e => h.2 (by rw [z' j e])]

theorem high_map (l : 1 ≤ p) (n : ℕ) (xs : List Entry) (h : GoodE xs) : GoodE (xs.map (raised p n)) := by
  exact raised_high n (bump p n) (by intro v;unfold bump;split <;> omega) xs h

theorem high_both {xs ys : List Entry} (l : 1 ≤ p) (n d : ℕ) (h : GoodE (xs ++ ys)) :
    GoodE (xs.map (raised p n) ++ ys.map fun v => (v.1,raise p d v.2)) := by
  cases xs with
  | nil => exact raised_high d id (fun _ e => e) ys h
  | cons x xs =>
    cases ys with
    | nil => rw [List.map_nil,List.append_nil];rw [List.append_nil] at h;exact high_map l _ _ h
    | cons y ys => cases xs <;> simp [GoodE]

theorem dense_loop {cs : List Column} {s : List Entry} (ok : Dense cs) (l : 1 ≤ p)
    (v : GoodE (c.entries ++ s)) (j n w : ℕ) (d : Column) :
    Dense (loop ⟨p,w,c,0,false⟩ ((Expr.ofColumns cs).snoc d) s j n) := by
  induction n generalizing j with
  | zero => rw [loop];simp [Dense]
  | succ n ih =>
    rw [loop,prepend,if_neg (by simp)]
    simp only [replace,raised_columns,TBMSY.Band.list_columns,Dense,List.mem_cons,List.mem_append]
    rintro a (rfl|m|m)
    · rw [high_iff,TBMS.Geometry.entries_of_list];exact high_both l _ _ v
    · obtain ⟨r,b,rfl⟩ := List.mem_map.mp m
      rw [high_iff,raised_entries];exact high_map l _ _ (high_iff.mp (ok _ b))
    exact ih _ _ m
theorem top (h : splice 0 (b.snoc d) ⟨p,b.columns.length+1,c,0,false⟩ n = some u) :
    ∃ t, u.columns = b.columns ++ t ∧ (Dense b.columns.tail → Dense t ∨ ∃ c, t.head? = some c ∧ ¬ High c) := by
  unfold splice at h
  dsimp only at h
  split at h
  · contradiction
  rename_i bound
  have pos : 1 ≤ p := by omega
  have lim : p ≤ b.columns.length := by omega
  have src : Expr.ofColumns ((b.snoc d).columns.drop p) = (Expr.ofColumns (b.columns.drop p)).snoc d := by
    apply Scope.cols_inj
    rw [TBMSY.Band.list_columns,Expr.columns,List.drop_append_of_le_length lim,Expr.columns,
      TBMSY.Band.list_columns]
  rw [Nat.sub_zero,src,if_neg (by simp),replace,fixed0] at h
  obtain rfl := Option.some.inj h
  refine ⟨_,TBMSY.Band.list_columns _,fun k => ?_⟩
  have ok : Dense (b.columns.drop p) := by
    rw [← Nat.add_sub_of_le pos,← List.drop_drop,List.drop_one]
    exact fun _ e => k _ (List.mem_of_mem_drop e)
  generalize retain _ _ _ _ = s
  by_cases v : GoodE (c.entries ++ s)
  · exact .inl (dense_loop ok pos v _ _ _ _)
  cases n with
  | zero => left;rw [loop];simp [Dense]
  | succ n =>
    right;rw [loop,prepend,if_neg (by simp)]
    refine ⟨_,rfl,?_⟩
    rw [high_iff,TBMS.Geometry.entries_of_list]
    unfold GoodE at v
    push Not at v
    cases m : c.entries with
    | nil =>
      rw [m,List.nil_append] at v
      by_cases k : s = []
      · simp [k]
      rw [v k];simp [raise]
    | cons a t =>
      rw [m,List.cons_append] at v
      obtain ⟨rfl,b⟩ := List.cons.inj (v (by simp))
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp b
      simp [raised,bump,raise]

theorem single (b : Expr) (d : Column) :
    ∃ t, (b.snoc d).columns = b.columns ++ t ∧ (Dense b.columns.tail → Dense t ∨ ∃ c, t.head? = some c ∧ ¬ High c) := by
  refine ⟨[d],rfl,fun _ => ?_⟩
  by_cases m : High d
  · left;simpa [Dense]
  exact .inr ⟨_,rfl,m⟩

theorem separate (h : Raw.fs (b.snoc (c.snoc p a)) n = some u) :
    ∃ t, u.columns = b.columns ++ t ∧ (Dense b.columns.tail → Dense t ∨ ∃ c, t.head? = some c ∧ ¬ High c) := by
  rw [Raw.fs,Raw.run,Nat.zero_add] at h
  cases e : locate (b.columns.length+1) a with
  | none => rw [e] at h;exact top h
  | some f =>
    rw [e] at h;dsimp only at h
    split at h
    · obtain rfl := Option.some.inj h;exact single _ _
    split at h
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h;exact single _ _
    obtain ⟨t,rfl⟩ := Ordinary.limited h;exact single _ _

end R5Global.Layers.Eps
