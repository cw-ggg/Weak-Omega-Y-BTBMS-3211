import R5PointAnchorRun
/-! 在普通 3211 的严格初段中计算原生展开秩。 -/
set_option autoImplicit false
namespace R5PointAnchor
open R5WReselectReview R4Validity
open R5TriProbe (R position)
open TBMS.Native TBMSY.BTBMS.NER
open  BTBMS.Closure Ordinal
attribute [local instance] R5WEqualityWindow.orderF
noncomputable section

noncomputable def code (x : Cut) := enc x.val.val
variable {x y : Cut}
theorem code_inj : Function.Injective code := fun _ _ h => Subtype.ext (Subtype.ext (enc_injective h))
theorem gen (x : Cut) : Raw.Generated (code x) := generated_of_std x.val.property

theorem code_lt : R x < R y ↔ ExprLt (code x) (code y) :=
  (R5TriProbe.compare x y).trans (lt_iff _ _).symm

private theorem exists_step (x : Cut) (n : ℕ) : ∃ y : Cut, Raw.fs (code x) n = some (code y) := by
  by_cases ne : code x = .nil
  · exact ⟨x,by rw [ne]; rfl⟩
  obtain ⟨z,e⟩ := all_indices _ (gen x) n
  obtain ⟨m,h⟩ := gen x
  obtain ⟨v,a,rfl⟩ := (generated_iff _).mp ⟨m,h.head ⟨ne,n,e⟩⟩
  exact ⟨⟨⟨v,a⟩,lt_trans ((lt_iff _ _).mp (fs_lt (gen x) ne e)) x.property⟩,e⟩

noncomputable def child (x : Cut) (n : ℕ) := (exists_step x n).choose

theorem fs (x : Cut) (n : ℕ) : Raw.fs (code x) n = some (code (child x n)) :=
  (exists_step x n).choose_spec

theorem next_code {n : ℕ} {b : Expr} (h : Raw.fs (code x) n = some b) : code (child x n) = b :=
  Option.some.inj ((fs x n).symm.trans h)

theorem expand (x : Cut) (n : ℕ) : BTBMS.expand x.val.val n = some (child x n).val.val := by
  have h := fs x n
  unfold code at h
  rw [fs_eq (std_inL x.val.property)] at h
  obtain ⟨_,p,t⟩ := Option.map_eq_some_iff.mp h
  exact p.trans (congrArg some (enc_injective t))

theorem smaller (ne : code x ≠ .nil) (n : ℕ) : R (child x n) < R x :=
  code_lt.mpr (fs_lt (gen x) ne (fs x n))

theorem cofinal {o : Ordinal.{0}} (h : o < R x) : ∃ n, o ≤ R (child x n) := by
  rw [R5TriProbe.position] at h
  obtain ⟨z,rfl⟩ := typein_surj below (h.trans (typein_lt_type below x))
  rw [← R5TriProbe.position,← R5TriProbe.position] at h
  obtain ⟨n,_,a,b,_⟩ := cofinal_raw (gen z) (gen x) (code_lt.mp h)
  rw [← next_code a] at b
  rw [← R5TriProbe.position]
  exact ⟨n,b.elim (fun t => (code_lt.mpr t).le) (fun e => (congrArg R (code_inj e)).le)⟩

theorem rank_nil (h : code x = .nil) : R x = 0 := by
  apply le_antisymm _ bot_le
  apply le_of_forall_lt
  intro o t
  rw [R5TriProbe.position] at t
  obtain ⟨z,rfl⟩ := typein_surj below (t.trans (typein_lt_type below x))
  rw [← R5TriProbe.position,← R5TriProbe.position] at t
  have h' := code_lt.mp t
  rw [h] at h'
  change cmp (code z) .nil = .lt at h'
  unfold TBMS.Native.cmp at h'
  cases k : (code z).comparators <;> simp [k,Expr.columns,lexRun] at h'

theorem rank_last {b : Expr} (h : code x = b.snoc .nil) : R x = Order.succ (R (child x 0)) := by
  apply le_antisymm _ (Order.succ_le_iff.mpr (smaller (by simp [h]) 0))
  apply le_of_forall_lt
  intro o t
  obtain ⟨n,a⟩ := cofinal t
  have e : child x n = child x 0 := by
    apply code_inj; apply Option.some.inj
    rw [← fs,← fs,h]; rfl
  rw [e] at a
  exact a.trans_lt (Order.lt_succ _)

noncomputable def Live (a : Expr) := ∃ b c v h, a = Expr.snoc b (Column.snoc c v h)
theorem Live.ne {a : Expr} (l : Live a) : a ≠ .nil := by
  obtain ⟨_,_,_,_,rfl⟩ := l; simp

theorem live_std (h : Live (code x)) : x.val.val ≠ .empty ∧ x.val.val.cols.getLast? ≠ some [] := by
  refine ⟨fun eq => h.ne (by rw [code,eq,enc_empty]),?_⟩
  obtain ⟨_,_,_,_,t⟩ := h
  intro e
  obtain ⟨cs,hcs⟩ := List.getLast?_eq_some_iff.mp e
  have b : x.val.val = .node (cs ++ [[]]) := by rw [← hcs]; cases x.val.val; rfl
  rw [code,b,enc_snoc] at t
  have m := (Expr.snoc.inj t).2
  change Column.nil = _ at m
  contradiction

theorem rank_limit (h : Live (code x)) : R x = ⨆ n, R (child x n) := by
  apply le_antisymm _ (Ordinal.iSup_le fun n => (smaller h.ne n).le)
  apply le_of_forall_lt
  intro o t
  obtain ⟨n,a⟩ := cofinal t
  obtain ⟨ne,live⟩ := live_std h
  have l : R (child x n) < R (child x (n+1)) := (R5TriProbe.compare _ _).mpr
    (expand_strictMono (std_inL x.val.property) live ne (Nat.lt_succ_self n) (expand x n) (expand x _))
  exact (a.trans_lt l).trans_le (Ordinal.le_iSup _ (n+1))
end
end R5PointAnchor
