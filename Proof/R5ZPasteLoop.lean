import R5ZSupportBT

/-! 将 Eps 的单裸门槛升至双裸。实展开的首列若过关，所有新列都过关。 -/
set_option maxHeartbeats 1800000
namespace R5ZPaste
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (code bare duo child)
open R5WReselectReview (Cut)
open R5Global
variable {a b u : Expr} {d c : Column} {p n : ℕ} {x z : Cut}

noncomputable def trio := duo.snoc 1 .nil

def Small (es : List Entry) := es.length ≤ 2 ∧ ∀ e ∈ es, e = (1,Expr.nil)
def High (c : Column) := ¬ Small c.entries
def Dense (t : List Column) := ∀ c ∈ t, High c
def Tall (x : Cut) := Ordinary.Clean x ∧ Dense (code x).columns.tail

theorem high_iff : High c ↔ c ≠ .nil ∧ c ≠ bare 1 ∧ c ≠ duo := by
  constructor
  · intro h
    exact ⟨by rintro rfl;apply h;simp [Small,Column.entries],
      by rintro rfl;apply h;simp [Small,bare,Column.entries],
      by rintro rfl;apply h;simp [Small,duo,bare,Column.entries]⟩
  rintro ⟨a,b,d⟩ ⟨l,m⟩
  cases e : c.entries with
  | nil => exact a (column_eq e)
  | cons u us =>
    rw [e] at m l
    obtain rfl := m u (.head _)
    cases us with
    | nil => exact b (column_eq e)
    | cons v vs =>
      obtain rfl := m v (.tail _ (.head _))
      have z : vs = [] := by simpa using l
      subst vs;exact d (column_eq e)

theorem small_map {xs : List Entry} {f : Entry → Entry}
    (k : ∀ e, f e = (1,Expr.nil) → e = (1,Expr.nil)) (h : Small (xs.map f)) : Small xs :=
  ⟨by simpa using h.1,fun e m => k e (h.2 _ (List.mem_map_of_mem m))⟩

theorem undo {f : ℕ → ℕ} (k : ∀ i, f i = 1 → i = 1) (p n : ℕ) (e : Entry)
    (h : (f e.1,raise p n e.2) = (1,Expr.nil)) : e = (1,Expr.nil) := by
  obtain ⟨i,H⟩ := e
  have e := k i (Prod.mk.inj h).1
  cases H with
  | nil => rw [e]
  | snoc => simp [raise] at h

theorem both {xs ys : List Entry} (l : 1 ≤ p) (n d : ℕ) (h : ¬ Small (xs ++ ys)) :
    ¬ Small (xs.map (raised p n) ++ ys.map fun v => (v.1,raise p d v.2)) := by
  rintro ⟨t,m⟩
  apply h
  simp only [List.length_append,List.length_map] at t
  refine ⟨by simpa,fun e b => ?_⟩
  rcases List.mem_append.mp b with z|z
  · exact undo (f:=bump p n) (by intro i;unfold bump;split <;> omega) p n e
      (m _ (List.mem_append_left _ (List.mem_map_of_mem z)))
  exact undo (f:=id) (fun _ h => h) p d e (m _ (List.mem_append_right _ (List.mem_map_of_mem z)))

theorem dense_loop {cs : List Column} {s : List Entry} (ok : Dense cs) (l : 1 ≤ p)
    (v : ¬ Small (c.entries ++ s)) (j n w : ℕ) (d : Column) :
    Dense (loop ⟨p,w,c,0,false⟩ ((Expr.ofColumns cs).snoc d) s j n) := by
  induction n generalizing j with
  | zero => rw [loop];simp [Dense]
  | succ n ih =>
    rw [loop,prepend,if_neg (by simp)]
    simp only [replace,raised_columns,TBMSY.Band.list_columns,Dense,List.mem_cons,List.mem_append]
    rintro a (rfl|m|m)
    · rw [High,TBMS.Geometry.entries_of_list];exact both l _ _ v
    · obtain ⟨r,b,rfl⟩ := List.mem_map.mp m
      rw [High,raised_entries];apply mt (small_map (undo (f:=bump p _) (by intro i;unfold bump;split <;> omega) _ _)) (ok _ b)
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
  by_cases v : ¬ Small (c.entries ++ s)
  · exact .inl (dense_loop ok pos v _ _ _ _)
  cases n with
  | zero => left;rw [loop];simp [Dense]
  | succ n =>
    right;rw [loop,prepend,if_neg (by simp)]
    refine ⟨_,rfl,?_⟩
    rw [High,TBMS.Geometry.entries_of_list]
    apply not_not.mpr
    have h := not_not.mp v
    simp only [Small,List.length_append,List.length_map,List.mem_append] at h ⊢
    refine ⟨h.1,fun e m => ?_⟩
    rcases m with b|b
    · obtain ⟨z,u,rfl⟩ := List.mem_map.mp b;rw [h.2 _ (.inl u)];simp [raised,bump,raise]
    obtain ⟨z,u,rfl⟩ := List.mem_map.mp b;rw [h.2 _ (.inr u)];rfl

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

end R5ZPaste
