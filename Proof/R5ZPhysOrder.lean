import R5ZBTLedger

/-! 实槽按父号、相对价，再转下一横列。紧凑序和该逐层次序一致。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT

abbrev Token (α : Type) := Lex (ℕ × α)

def tokens {α : Type} (l : Row α) : List (Token α) := l.map toLex

def board (cs : List Column) := cs.map tokens

theorem tokens_inj {α : Type} : Function.Injective (tokens (α := α)) :=
  List.map_injective_iff.mpr (fun _ _ h => congrArg ofLex h)

@[simp] theorem tokens_cons {α : Type} (x : ℕ × α) (c : Row α) :
    tokens (x :: c) = toLex x :: tokens c := rfl

@[simp] theorem tokens_append {α : Type} (a b : Row α) :
    tokens (a ++ b) = tokens a ++ tokens b := List.map_append

@[simp] theorem tokens_drop {α : Type} (a : Row α) (k : ℕ) :
    tokens (a.drop k) = (tokens a).drop k := by simp [tokens, List.map_drop]

theorem cmp_lt (a b : Column) :
    Tree.cmpCol compare a b = .lt ↔ tokens a < tokens b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact iff_of_false (by decide) (lt_irrefl _)
    | cons y b => exact iff_of_true rfl (List.nil_lt_cons _ _)
  | cons x a ih =>
    cases b with
    | nil => exact iff_of_false (by simp [Tree.cmpCol]) (List.not_lt_nil _)
    | cons y b =>
      rcases x with ⟨p,H⟩
      rcases y with ⟨q,G⟩
      rw [Tree.cmpCol,tokens_cons,tokens_cons,List.cons_lt_cons_iff,Prod.Lex.lt_iff]
      rcases lt_trichotomy p q with h|rfl|h
      · exact iff_of_true (by rw [compare_lt_iff_lt.mpr h];rfl) (.inl (.inl h))
      · rw [compare_eq_iff_eq.mpr rfl]
        rcases lt_trichotomy H G with lt|rfl|lt
        · have k : Tree.cmp compare H G = .lt := lt
          exact iff_of_true (by rw [k];rfl) (.inl (.inr ⟨rfl,lt⟩))
        · rw [Tree.cmp_self]
          simpa using ih b
        · have k : Tree.cmp compare H G = .gt := by
            rw [Tree.cmp_eq_swap]; rw [show Tree.cmp compare G H = .lt from lt];rfl
          simp [k,Ordering.then,lt.not_gt,lt.ne',toLex.injective.eq_iff]
      · simp [compare_gt_iff_gt.mpr h,Ordering.then,h.not_gt,h.ne',toLex.injective.eq_iff]

theorem board_lt (a b : List Column) :
    (Tree.node a : Forest) < Tree.node b ↔ board a < board b := by
  change Tree.cmpCols compare a b = .lt ↔ _
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact iff_of_false (by decide) (lt_irrefl _)
    | cons y b => exact iff_of_true rfl (List.nil_lt_cons _ _)
  | cons x a ih =>
    cases b with
    | nil => exact iff_of_false (by simp [Tree.cmpCols]) (List.not_lt_nil _)
    | cons y b =>
      change _ ↔ tokens x :: board a < tokens y :: board b
      rw [Tree.cmpCols,List.cons_lt_cons_iff]
      rcases lt_trichotomy (tokens x) (tokens y) with lt|eq|lt
      · exact iff_of_true (by rw [(cmp_lt _ _).mpr lt]; rfl) (.inl lt)
      · obtain rfl := tokens_inj eq
        rw [Tree.cmpCol_self]
        simpa using ih b
      · have g : Tree.cmpCol compare x y = .gt := by
          rw [Tree.cmpCol_eq_swap,(cmp_lt _ _).mpr lt];rfl
        simp [g,Ordering.then,lt.not_gt,lt.ne']

theorem board_le (a b : List Column) :
    (Tree.node a : Forest) ≤ Tree.node b ↔ board a ≤ board b := by
  rw [← not_lt,board_lt,not_lt]

theorem price_lt (x : ℕ) (a b : Column) :
    tokens (priceRow x a) < tokens (priceRow x b) ↔ tokens a < tokens b := by
  induction a generalizing b with
  | nil => cases b <;> simp [tokens,priceRow]
  | cons y a ih =>
    cases b with
    | nil => simp [tokens,priceRow]
    | cons z b =>
      rcases y with ⟨p,H⟩
      rcases z with ⟨q,G⟩
      change toLex (p,relKey x H) :: tokens (priceRow x a) <
        toLex (q,relKey x G) :: tokens (priceRow x b) ↔ _
      rw [List.cons_lt_cons_iff,tokens_cons,tokens_cons,List.cons_lt_cons_iff,ih]
      simp [Prod.Lex.lt_iff,relKey_lt_iff,toLex.injective.eq_iff,(relKey_injective x).eq_iff]

theorem price_eq (x : ℕ) (a b : Column) :
    tokens (priceRow x a) = tokens (priceRow x b) ↔ a = b := by
  rw [le_antisymm_iff,← not_lt,← not_lt,price_lt,price_lt,not_lt,not_lt,
    ← le_antisymm_iff,tokens_inj.eq_iff]

theorem compare_rows (x : ℕ) (a b : Column) (A B : List Column) :
    (Tree.node (a :: A) : Forest) < Tree.node (b :: B) ↔
      tokens (priceRow x a) < tokens (priceRow x b) ∨
      tokens (priceRow x a) = tokens (priceRow x b) ∧ (Tree.node A : Forest) < Tree.node B := by
  rw [board_lt,board_lt,price_lt,price_eq]
  change tokens a :: board A < tokens b :: board B ↔ _
  rw [List.cons_lt_cons_iff,tokens_inj.eq_iff]

/-- 比较任意两个截点以后的完整列片。 -/
theorem pointwise {α : Type} [LinearOrder α] {a b : List α}
    (h : ∀ (i : ℕ) x, a[i]? = some x → ∃ y, b[i]? = some y ∧ x ≤ y) : a ≤ b := by
  induction a generalizing b with
  | nil => exact le_of_not_gt (List.not_lt_nil _)
  | cons x a ih =>
    obtain ⟨y,z,l⟩ := h 0 x rfl
    cases b with
    | nil => contradiction
    | cons y' b =>
      obtain rfl := Option.some.inj z
      rcases l.eq_or_lt with rfl|lt
      · exact List.cons_le_cons _ (ih fun i v t => h (i+1) v t)
      exact le_of_lt (List.Lex.rel lt)

theorem spcol_drop (k n : ℕ) (a : Column) :
    tokens ((spCol k a).1.drop n) ≤ tokens (a.drop n) := by
  apply pointwise
  intro i x hi
  rw [tokens,List.getElem?_map,List.getElem?_drop] at hi
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hi
  obtain ⟨z,j,hz,rfl⟩ := spCol_getElem? k a (n+i) y hy
  exact ⟨toLex z,by simp [tokens,List.getElem?_map,List.getElem?_drop,hz],
    Prod.Lex.le_iff.mpr (.inr ⟨rfl,safePrefix_le z.2 j⟩)⟩

/-- 无须切口位于最终路径，整张安全前缀在同号同游标的后片上只会下降。 -/
theorem root_tail_le (E : Forest) (rd : RootData) (k n : ℕ) :
    rootTail (safePrefix E k) rd n ≤ rootTail E rd n := by
  rw [rootTail,rootTail,board_le]
  apply pointwise
  intro i x hi
  cases i with
  | zero =>
    obtain rfl := Option.some.inj hi
    refine ⟨_,rfl,?_⟩
    cases e : (safePrefix E k).colAt rd.col with
    | none => simp [tokens];exact le_of_not_gt (List.not_lt_nil _)
    | some a =>
      obtain ⟨b,hb,_,_,h⟩ := colAt_safePrefix e
      rw [hb,Option.getD_some,Option.getD_some]
      apply pointwise
      intro i x hi
      rw [tokens,List.getElem?_map,List.getElem?_drop] at hi
      obtain ⟨⟨q,H⟩,hy,rfl⟩ := Option.map_eq_some_iff.mp hi
      obtain ⟨G,j,hz,rfl⟩ := h _ q H hy
      exact ⟨toLex (q,G),by simp [tokens,List.getElem?_map,List.getElem?_drop,hz],
        Prod.Lex.le_iff.mpr (.inr ⟨rfl,safePrefix_le G j⟩)⟩
  | succ j =>
    simp only [board,List.map_cons,List.getElem?_cons_succ,List.getElem?_map,
      List.getElem?_drop] at hi ⊢
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hi
    cases e : (safePrefix E k).forestAt rd.col.path with
    | none => rw [e] at hy;simp [Tree.empty,Tree.cols] at hy
    | some F =>
      obtain ⟨⟨cs⟩,i,hF,rfl⟩ := forestAt_spF _ _ _ _ e
      rw [e] at hy
      obtain ⟨z,l,_,hz,rfl⟩ := spCols_getElem? i cs (rd.idx+1+j) y hy
      rw [hF]
      exact ⟨tokens z,by simp [Tree.cols,hz],spcol_drop l 0 z⟩

end R5Z.Phys
