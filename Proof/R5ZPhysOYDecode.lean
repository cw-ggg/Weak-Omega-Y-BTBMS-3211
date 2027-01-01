import R5ZPhysOYRead

/-! 由实父字逐行取旧表的最低可用行。不调用原生续写，也不猜段的右端点。 -/
namespace R5Z.OY.Physical
open OmegaY.Normalization.Scale
open OmegaY.Expansion.Dynamics (Expr)
noncomputable section
variable {A : Table} {x i j n : ℕ} {h g : Addr} {U V : Column} {X : List ℕ}
  {ok : Addr → Prop}

def LeastRow (A : Table) (i : ℕ) (ok : Addr → Prop) (h : Addr) : Prop :=
  Loc A i h ∧ ok h ∧ ∀ ⦃g⦄, Loc A i g → ok g → h ≤ g

theorem least_exists (y : ∃ g, Loc A i g ∧ ok g) : ∃ h, LeastRow A i ok h := by
  obtain ⟨g,loc,k⟩ := y
  let s := {h | Loc A i h ∧ ok h ∧ h ≤ g}
  have fin : s.Finite := (Table.local_finite loc).subset fun _ w => ⟨w.1,w.2.2⟩
  obtain ⟨h,⟨t,e,l⟩,m⟩ := max_on (α := OrderDual Addr) (s := s) fin ⟨g,loc,k,le_rfl⟩
  refine ⟨h,t,e,?_⟩
  intro a u z
  rcases le_total a g with r|r
  · exact m a ⟨u,z,r⟩
  exact l.trans r

def pick (A : Table) (i : ℕ) (ok : Addr → Prop) : Option Addr := by
  classical
  exact if y : ∃ g, Loc A i g ∧ ok g then some (least_exists y).choose else none

theorem pick_iff : pick A i ok = some h ↔ LeastRow A i ok h := by
  unfold pick
  split
  next y =>
    have w := (least_exists y).choose_spec
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ w,fun a => le_antisymm (w.2.2 a.1 a.2.1) (a.2.2 w.1 w.2.1)⟩
  next no => exact ⟨fun e => by contradiction,fun z => (no ⟨h,z.1,z.2.1⟩).elim⟩

noncomputable def decode (A : Table) (n : ℕ) (ok : Addr → Prop) : List ℕ → Option Column
  | [] => some (fun _ _ => False)
  | i :: X => if i < n then
      (pick A i ok).bind fun h =>
      (decode A (i+1) (fun g => ok g ∧ h < g) X).bind fun V =>
      some (attach A i h V)
    else none

theorem decode_cons : decode A n ok (i::X) = some U ↔
    i < n ∧ ∃ h V, LeastRow A i ok h ∧
      decode A (i+1) (fun g => ok g ∧ h < g) X = some V ∧ U = attach A i h V := by
  rw [decode]
  by_cases l : i < n
  · simp only [if_pos l,and_iff_right l,Option.bind_eq_some_iff,Option.some.injEq,
      ← pick_iff]
    constructor
    · rintro ⟨h,p,V,d,e⟩
      exact ⟨h,V,p,d,e.symm⟩
    rintro ⟨h,V,p,d,e⟩
    exact ⟨h,p,V,d,e.symm⟩
  simp [l]

theorem trace_congr (t : Trace U n ok X)
    (same : ∀ ⦃g i⦄, i < n → ok g → (U g i ↔ V g i)) : Trace V n ok X := by
  induction t with
  | nil e => exact .nil fun ⦃_ _⦄ l k y => e l k ((same l k).mpr y)
  | cons w _ ih =>
    exact .cons ⟨w.lt,w.allow,(same w.lt w.allow).mp w.bit,
      fun ⦃_ _⦄ l k y => w.last l k ((same l k).mpr y),
      fun ⦃_⦄ k y => w.least k ((same w.lt k).mpr y)⟩
      (ih fun ⦃_ _⦄ l k => same l k.1)

theorem decode_sound (d : decode A n ok X = some U) :
    (∀ ⦃g i⦄, U g i → Loc A i g ∧ i < n) ∧ Trace U n ok X := by
  induction X generalizing U n ok with
  | nil =>
    rw [decode,Option.some.injEq] at d
    subst U
    exact ⟨fun ⦃_ _⦄ y => y.elim,.nil fun ⦃_ _⦄ _ _ y => y⟩
  | cons i X ih =>
    obtain ⟨l,h,V,k,y,rfl⟩ := decode_cons.mp d
    obtain ⟨shape,t⟩ := ih y
    have cap : ∀ ⦃g j⦄, attach A i h V g j → Loc A j g ∧ j ≤ i := by
      rintro g j (w|w)
      · exact ⟨w.1.start,w.1.le⟩
      exact ⟨(shape w).1,Nat.le_of_lt_succ (shape w).2⟩
    refine ⟨fun ⦃_ _⦄ w => ⟨(cap w).1,(cap w).2.trans_lt l⟩,
      .cons ⟨l,k.2.1,.inl ⟨.self k.1,le_rfl⟩,fun ⦃_ _⦄ _ _ w => (cap w).2,
        fun ⦃_⦄ o w => k.2.2 (cap w).1 o⟩ ?_⟩
    apply trace_congr (t.widen l (fun ⦃_ _⦄ _ w => (shape w).2))
    exact fun ⦃_ _⦄ _ e => ⟨Or.inr,fun w => w.resolve_left fun z => e.2.not_ge z.2⟩

theorem shrink (t : Trace U n ok X) (l : i ≤ n)
    (cap : ∀ ⦃g j⦄, j < n → ok g → U g j → j < i) : Trace U i ok X := by
  induction t with
  | nil e => exact .nil fun ⦃_ _⦄ k => e (k.trans_le l)
  | cons w _ ih =>
    exact .cons ⟨cap w.lt w.allow w.bit,w.allow,w.bit,
      fun ⦃_ _⦄ k => w.last (k.trans_le l),w.least⟩
      (ih fun ⦃_ _⦄ k z => cap k z.1)

/-- 任一真实余字单独可读。旧字给出的筛子以上，逐格完整恢复。 -/
theorem decode_suffix (v : Fits A x U) (t : Trace U n ok X)
    (cap : ∀ ⦃g j⦄, ok g → U g j → j < n) :
    ∃ V, decode A n ok X = some V ∧ (∀ ⦃g j⦄, V g j → U g j) ∧
      ∀ ⦃g j⦄, ok g → U g j → V g j := by
  induction X generalizing n ok with
  | nil =>
    cases t with
    | nil e => exact ⟨_,rfl,fun ⦃_ _⦄ y => y.elim,fun ⦃_ _⦄ k w => e (cap k w) k w⟩
  | cons i X ih =>
    cases t with
    | @cons _ _ h _ w t =>
      have k : LeastRow A i ok h := by
        refine ⟨(v.shape w.bit).1,w.allow,?_⟩
        intro g z y
        rcases le_total h g with l|l
        · exact l
        exact w.least y (v.lower w.bit z l)
      have bound : ∀ ⦃g j⦄, ok g → U g j → j ≤ i := fun ⦃_ _⦄ y z => w.last (cap y z) y z
      obtain ⟨V,d,sub,a⟩ := ih (shrink t w.lt
        (fun ⦃_ _⦄ _ y z => Nat.lt_succ_of_le (bound y.1 z)))
        (fun ⦃_ _⦄ y z => Nat.lt_succ_of_le (bound y.1 z))
      refine ⟨_,decode_cons.mpr ⟨w.lt,h,V,k,d,rfl⟩,?_,?_⟩
      · exact fun ⦃_ _⦄ z => z.elim (fun u => single_sub v w.bit u) (fun u => sub u)
      intro g j y z
      rcases le_or_gt g h with l|l
      · rcases (bound y z).eq_or_lt with rfl|m
        · exact .inl ⟨.self (v.shape z).1,l⟩
        exact .inl ⟨.inr ((v.branch w.bit m l).mp z),l⟩
      exact .inr (a ⟨y,l⟩ z)

theorem decode_iff (v : Fits A x U) :
    decode A x (fun _ => True) X = some U ↔ Trace U x (fun _ => True) X := by
  refine ⟨fun y => (decode_sound y).2,?_⟩
  intro t
  obtain ⟨V,d,z,k⟩ := decode_suffix v t (fun ⦃_ _⦄ _ w => (v.shape w).2)
  have e : V = U := column_eq fun _ _ => ⟨fun w => z w,fun w => k trivial w⟩
  exact d.trans (congrArg some e)

variable {s : Expr} {w : 0 < len s} {m : ℕ}

theorem decode_digit : decode (code s) (len s) (fun _ => True) X = some (digit s w m) ↔
    Word s w m X := decode_iff (digit_admissible w m).fits

/-- 不依赖候选数字的检验。逐行反读成功后，只检查所得唯一列的段条件。 -/
theorem decode_word (w : 0 < len s) :
    (∃ U, decode (code s) (len s) (fun _ => True) X = some U ∧ Plan (code s) (len s) U) ↔
      ∃! m, Word s w m X := by
  rw [← word_iff]
  exact ⟨fun ⟨U,d,a⟩ => ⟨U,a,(decode_sound d).2⟩,fun ⟨U,a,t⟩ =>
    ⟨U,(decode_iff ((plan_iff (code_order s)).mp a).fits).mpr t,a⟩⟩

end
end R5Z.OY.Physical
