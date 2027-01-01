import R5ZPhysCut

/-! 实际恢复的高段严格放大时，任意新低段都不影响整体增加。
    从真改动的切分逐步导出 (6.8) 所需的旧上界。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {x z i q p : ℕ} {R T : Row Key} {Q : List Key} {A B W V : Stack}
  {a b : Column} {D H F : Forest} {log : List (List Key × Forest)}

theorem pays_over (n : Noninc (tokens R)) (h : Pays R x Q) (l : Q ≠ []) :
    ∃ i, (∀ j ≤ i, PhysBT.parent R j = some x) ∧ Q ≤ due R i := by
  obtain ⟨U,pre,z⟩ := h
  have sorted := bill_sorted n pre
  have lt : 0 < U.length := List.length_pos_iff.mpr (fun e => l (le_antisymm (z.trans_eq e) (nil_le_list _)))
  obtain ⟨T,rfl⟩ := pre
  refine ⟨U.length-1,fun j h => bill_at x U T (by omega),?_⟩
  rw [due,cutQuery,keys_append,keys_bill,Nat.sub_add_cancel lt,List.take_left,nu_of_noninc sorted];exact z

theorem over_mono (s : Noninc (tokens R)) (t : Noninc (tokens T))
    (cap : ∀ a ∈ T, a.1 ≤ x) (le : tokens R ≤ tokens T) (h : Over R x Q) : Over T x Q := by
  obtain ⟨U,pre,l⟩ := over_bill s h
  obtain ⟨i,a,k⟩ := pays_over t ((show Pays R x U from ⟨U,pre,le_rfl⟩).raise le cap)
    (fun e => List.not_lt_nil _ (e ▸ l))
  exact ⟨i,a,l.trans_le k⟩

def Above (x : ℕ) (Q : List Key) (z : ℕ) (c : Column) : Prop :=
  Noninc (tokens (priceRow z c)) ∧ ∃ p, PhysBT.parent (priceRow z c) 0 = some p ∧ x ≤ p ∧
    (x = p → Over (priceRow z c) x Q)

def Below (x : ℕ) (Q : List Key) (z : ℕ) (c : Column) : Prop :=
  Noninc (tokens (priceRow z c)) ∧ (∀ a ∈ priceRow z c, a.1 ≤ x) ∧ ¬Over (priceRow z c) x Q

theorem separate (h : Above x Q z b) (l : Below x Q z a) : forest [a] < forest [b] := by
  rw [single_price z]
  by_contra! le
  obtain ⟨n,p,f,k,v⟩ := h
  rcases k.eq_or_lt with rfl|gt
  · exact l.2.2 (over_mono n l.1 l.2.1 le (v rfl))
  obtain ⟨s,T,t⟩ := (head_iff _ _).mp f
  rw [t] at le
  cases u : priceRow z a with
  | nil => rw [u] at le;exact ((List.nil_lt_cons _ _).not_ge le).elim
  | cons y R =>
    rw [u,tokens_cons] at le
    have lt : y.1 < p := (l.2.1 _ (by rw [u];exact List.mem_cons_self)).trans_lt gt
    exact le.not_gt (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl lt)) : toLex y :: tokens R <
      OY.Physical.tag p s :: T)

theorem same_prefix (A : Stack) (l : forest W < forest V) : forest (A ++ W) < forest (A ++ V) := by
  induction A with
  | nil => exact l
  | cons a A ih => exact lt_of_not_ge (fun n => ih.not_ge ((cons_le a _ _).mp n))

/-- 真动作将严格高段 A 提到 B。若两段只差延长，需另查首个新增位置高于切口。 -/
structure UndoAt (x : ℕ) (Q : List Key) (D H : Forest) : Prop where
  split : ∃ A B W V : Stack, D = forest (A ++ W) ∧ H = forest (B ++ V) ∧
    forest A < forest B ∧ (∀ b T, B = A ++ b::T → Above x Q (x+1+A.length) b) ∧
    (∀ a T, W = a::T → Below x Q (x+1+A.length) a)

theorem UndoAt.grow (h : UndoAt x Q D H) : D < H := by
  obtain ⟨A,B,W,V,rfl,rfl,l,u,v⟩ := h.split
  rcases extend_or_prefix l.le with ⟨T,rfl⟩|g
  · rw [List.append_assoc]
    apply same_prefix
    cases T with
    | nil => rw [List.append_nil] at l;exact (lt_irrefl _ l).elim
    | cons b T =>
      cases W with
      | nil => exact show forest [] < forest (b :: (T ++ V)) from rfl
      | cons a W => exact head_lt (separate (u _ _ rfl) (v _ _ rfl)) _ _
  exact (g W).trans_le ((board_le _ _).mpr (by simp [board,OY.pre_le]))

inductive Undoes (x : ℕ) : Forest → List (List Key × Forest) → Prop where
  | nil {D : Forest} : Undoes x D []
  | more {D H : Forest} {s : List Key} {log : List (List Key × Forest)} :
      UndoAt x s D H → Undoes x H log → Undoes x D ((s,H)::log)

theorem Undoes.bound (a : Undoes x D log) (Q : List Key) : D ≤ history D log Q := by
  induction a with
  | nil => exact le_rfl
  | @more D H s log step _ ih =>
    unfold history at *
    cases m : (log.filter (fun e => decide (e.1 ≤ Q))).getLast? with
    | none =>
      have empty := List.getLast?_eq_none_iff.mp m
      simp only [List.filter_cons,empty]
      split
      · exact step.grow.le
      exact le_rfl
    | some y =>
      rw [m] at ih
      apply step.grow.le.trans
      rw [List.filter_cons]
      split
      · cases e : log.filter (fun e => decide (e.1 ≤ Q)) with
        | nil => rw [e] at m;contradiction
        | cons k l => rw [List.getLast?_cons_cons,← e,m];exact ih
      rw [m];exact ih

end R5Z.Phys
