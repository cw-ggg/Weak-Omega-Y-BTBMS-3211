import R5ZPhysOYPrice

/-! 单列区间的三种末笔。早父余段保留原槽，不参与同父低尾的抹除。 -/
namespace R5Z.OY.Physical
open OmegaY.Normalization.Scale
noncomputable section
variable {α : Type} [LinearOrder α] {A : Table} {i j : ℕ} {g h : Addr}
  {a b : α} {V : List α} {X : List ℕ} {ok : Addr → Prop}
  {C D : List (Token α)} {fee : ℕ → Addr → α}

def EarlierTail (i : ℕ) (T : List (Token α)) := T = [] ∨ ∃ j, j < i ∧ Starts j T

theorem keep_early (t : EarlierTail i D) (a : α) : credit [tag i a] D = tag i a :: D := by
  rcases t with rfl|⟨j,l,b,T,rfl⟩
  · rfl
  have k : tag j b < tag i a := Prod.Lex.lt_iff.mpr (.inl l)
  rw [credit,if_neg k.not_gt,nil_credit]

theorem tag_lt (l : a < b) : tag i a < tag i b := Prod.Lex.lt_iff.mpr (.inr ⟨rfl,l⟩)

theorem low_last (r : pick A i ok = some h) (l : a ≤ fee i h) :
    Pricing A fee ok [i] [tag i a] := by
  refine .last r ⟨a,[],rfl⟩ ?_
  rcases l.eq_or_lt with rfl|m
  · exact le_rfl
  exact le_of_lt (List.Lex.rel (tag_lt m))

/-- 非底父的末高结余 V 先在同父归约，取到整费后不许另附早父。 -/
theorem high_last (r : pick A i ok = some h) (nz : V ≠ []) (l : V ≤ [fee i h])
    (top : V = [fee i h] → D = []) : Pricing A fee ok [i] (V.map (tag i) ++ D) := by
  cases V with
  | nil => contradiction
  | cons a V =>
    refine .last r ⟨a,_,rfl⟩ ?_
    rcases consLe.mp l with m|⟨rfl,k⟩
    · exact le_of_lt (List.Lex.rel (tag_lt m))
    cases V with
    | nil => rw [top rfl]; exact le_rfl
    | cons b V => exact ((List.nil_lt_cons _ _).not_ge k).elim

/-- 底父终高前一档价为 a。若实价以 a 开头，则至少还有另一件同父费。 -/
theorem band_last (r : pick A i ok = some h)
    (s : pick A i (fun g => ok g ∧ h < g) = some g)
    (lower : [fee i h] < V) (upper : V ≤ [fee i g]) (top : V = [fee i g] → D = [])
    (desc : Desc V) : Pricing A fee ok [i,i] (V.map (tag i) ++ D) := by
  cases V with
  | nil => exact (List.not_lt_nil _ lower).elim
  | cons a V =>
    rcases List.cons_lt_cons_iff.mp lower with m|⟨rfl,k⟩
    · have p := high_last s (List.cons_ne_nil _ _) upper top
      have e := Pricing.step r p
      rw [List.map_cons,List.cons_append,credit,if_pos (tag_lt m)] at e
      exact e
    cases V with
    | nil => exact (lt_irrefl _ k).elim
    | cons b V =>
      have m : fee i h < fee i g := (consLe.mp upper).resolve_right fun y =>
        (List.nil_lt_cons _ _).not_ge y.2
      have l : b ≤ fee i h := desc.le List.mem_cons_self
      have f : b :: V < [fee i g] := List.Lex.rel (l.trans_lt m)
      have p := high_last (D := D) s (List.cons_ne_nil b V) f.le (fun y => (f.ne y).elim)
      have e := Pricing.step r p
      have no : ¬ tag i (fee i h) < tag i b := by
        rcases l.eq_or_lt with rfl|l
        · exact lt_irrefl _
        exact (tag_lt l).not_gt
      rw [List.map_cons,List.cons_append,credit,if_neg no,nil_credit] at e
      exact e

/-- 更早同父档在高档前严格较低时，给定结余不变。 -/
theorem erase_earlier (r : pick A i ok = some h) (l : fee i h < a)
    (p : Pricing A fee (fun g => ok g ∧ h < g) X (tag i a :: D)) :
    Pricing A fee ok (i::X) (tag i a :: D) := by
  have e := Pricing.step r p
  rw [credit,if_pos (tag_lt l)] at e
  exact e


theorem group_credit (t : EarlierTail i D) (a : α) (V : List α) :
    credit [tag i a] (V.map (tag i) ++ D) = (credit [a] V).map (tag i) ++ D := by
  cases V with
  | nil => exact keep_early t a
  | cons b V =>
    have same : tag i a < tag i b ↔ a < b := by simp [tag,Prod.Lex.lt_iff]
    simp only [List.map_cons,List.cons_append,credit,same]
    split <;> rfl

inductive Group (A : Table) (fee : ℕ → Addr → α) (i : ℕ) :
    (Addr → Prop) → List α → (Addr → Prop) → Prop where
  | nil {ok : Addr → Prop} : Group A fee i ok [] ok
  | cons {ok stop : Addr → Prop} {h : Addr} {V : List α}
      (read : pick A i ok = some h) (rest : Group A fee i (fun g => ok g ∧ h < g) V stop) :
      Group A fee i ok (fee i h :: V) stop

/-- 按逐行实父词计价与分组计价完全一致。 -/
theorem gross_group {stop : Addr → Prop} (k : Group A fee i ok V stop)
    (t : EarlierTail i (gross A fee stop X)) :
    gross A fee ok (List.replicate V.length i ++ X) =
      (reduce V).map (tag i) ++ gross A fee stop X := by
  induction k with
  | nil => rfl
  | cons r _ ih =>
    rw [List.length_cons,List.replicate_succ,List.cons_append,gross,r]
    simp only [ih t,group_credit t,reduce]


omit [LinearOrder α] in
theorem read_group {U : Column} {x n m : ℕ} (fee : ℕ → Addr → α)
    (v : Fits A x U) (z : Trace U n ok (List.replicate m i ++ X)) :
    ∃ V stop, V.length = m ∧ Group A fee i ok V stop ∧ Trace U n stop X ∧
      (∀ g, stop g → ok g) := by
  induction m generalizing ok with
  | zero => exact ⟨[],ok,rfl,.nil,z,fun _ y => y⟩
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append] at z
    cases z with
    | cons a b =>
      obtain ⟨V,stop,l,t,y,s⟩ := ih b
      exact ⟨_ :: V,stop,by rw [List.length_cons,l],.cons (head_pick v a) t,y,
        fun g u => (s g u).1⟩

theorem gross_segment {U : Column} {x n m : ℕ} (fee : ℕ → Addr → α)
    (v : Fits A x U) (z : Trace U n ok (List.replicate (m+1) i ++ X))
    (cut : X.head? ≠ some i) : ∃ V stop, V.length = m+1 ∧ Group A fee i ok V stop ∧
      Trace U n stop X ∧ gross A fee ok (List.replicate (m+1) i ++ X) =
        (reduce V).map (tag i) ++ gross A fee stop X := by
  obtain ⟨V,stop,l,t,y,s⟩ := read_group fee v z
  refine ⟨V,stop,l,t,y,?_⟩
  rw [← l]
  apply gross_group t
  cases X with
  | nil => exact .inl rfl
  | cons j X =>
    refine .inr ⟨j,?_,(gross_priced v y).starts v y⟩
    rw [List.replicate_succ,List.cons_append] at z
    cases z with
    | cons a _ =>
      cases y with
      | cons b _ =>
        exact (a.last b.lt (s _ b.allow) b.bit).lt_of_ne fun e => cut (by rw [e];rfl)

end
end R5Z.OY.Physical
