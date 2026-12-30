import R5GlobalTotal

/-! 普通展开的外层分界。新接的块若以活动列开始，且旧前段除第一列外都活动，整个新段都活动。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Global.Ordinary
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (code bare child)
open R5WReselectReview (Cut)
variable {a b u : Expr} {d c : Column} {p n : ℕ} {x z : Cut}

abbrev Solid (t : List Column) := Column.nil ∉ t

theorem active_loop {cs : List Column} {s : List Entry} (ok : Solid cs) (v : c ≠ .nil ∨ s ≠ [])
    (j n w : ℕ) (d : Column) :
    Solid (loop ⟨p,w,c,0,false⟩ ((Expr.ofColumns cs).snoc d) s j n) := by
  induction n generalizing j with
  | zero => rw [loop];simp [Solid]
  | succ n ih =>
    rw [loop,prepend,if_neg (by simp)]
    simp only [replace,raised_columns,TBMSY.Band.list_columns,Solid,List.mem_cons,List.mem_append,
      not_or]
    refine ⟨?_,?_,ih _⟩
    · intro e
      have h := congrArg Column.entries e
      rw [TBMS.Geometry.entries_of_list,Column.entries] at h
      have q := List.append_eq_nil_iff.mp h.symm
      exact v.elim (fun t => t (column_eq (List.map_eq_nil_iff.mp q.1)))
        (fun t => t (List.map_eq_nil_iff.mp q.2))
    intro g
    obtain ⟨r,m,k⟩ := List.mem_map.mp g
    cases r with
    | nil => exact ok m
    | snoc => rw [raiseColumn] at k;contradiction

theorem top (h : splice 0 (b.snoc d) ⟨p,b.columns.length+1,c,0,false⟩ n = some u) :
    ∃ t, u.columns = b.columns ++ t ∧ (Solid b.columns.tail → Solid t ∨ t.head? = some .nil) := by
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
  have ok : Solid (b.columns.drop p) := by
    rw [← Nat.add_sub_of_le pos,← List.drop_drop,List.drop_one]
    exact fun e => k (List.mem_of_mem_drop e)
  generalize retain _ _ _ _ = s
  by_cases v : c ≠ .nil ∨ s ≠ []
  · exact .inl (active_loop ok v _ _ _ _)
  push Not at v
  obtain ⟨rfl,rfl⟩ := v
  cases n with
  | zero => left;rw [loop];simp [Solid]
  | succ n => right;rw [loop,prepend,if_neg (by simp)];rfl

theorem limited {f : Focus} (h : splice 0 (b.snoc (c.snoc p a)) (above f) n = some u) :
    ∃ d, u = b.snoc d := by
  unfold splice at h
  split at h
  · contradiction
  dsimp only at h
  split at h
  · contradiction
  obtain rfl := Option.some.inj h
  rw [above,replace,fixed0];exact ⟨_,rfl⟩

theorem single (b : Expr) (d : Column) :
    ∃ t, (b.snoc d).columns = b.columns ++ t ∧ (Solid b.columns.tail → Solid t ∨ t.head? = some .nil) := by
  refine ⟨[d],rfl,fun _ => ?_⟩
  cases d <;> simp [Solid]

theorem separate (h : Raw.fs (b.snoc (c.snoc p a)) n = some u) :
    ∃ t, u.columns = b.columns ++ t ∧ (Solid b.columns.tail → Solid t ∨ t.head? = some .nil) := by
  rw [Raw.fs,run,Nat.zero_add] at h
  cases e : locate (b.columns.length+1) a with
  | none => rw [e] at h;exact top h
  | some f =>
    rw [e] at h;dsimp only at h
    split at h
    · obtain rfl := Option.some.inj h;exact single _ _
    split at h
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h;exact single _ _
    obtain ⟨t,rfl⟩ := limited h;exact single _ _

end R5Global.Ordinary
