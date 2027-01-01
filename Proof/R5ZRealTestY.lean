import R5ZStableEntryYMachine

/-! 原始 Y 头的有限判定。仅比较根下标至少为 2 的返回。 -/
set_option autoImplicit false
namespace R5ZRealTestY
open R5Z R5Z.Letter R5Z.Outer R5ZZoneYRun
open OmegaY.Normalization Scale Table
open OmegaY.Expansion.Dynamics (Expr)

abbrev Cells := ℕ → ℕ → Option Addr

/-- 同一次扫描的所有格子共用整数词的最高标表。 -/
def cells (w : Word) : Cells :=
  let a := CrownThin.input w
  let n := w.length
  fun x i => if x < n then CrownThin.cell a x i else none

/-- 把上游的逐列读取作用于共用的表。 -/
def readCol (c : Cells) (x : ℕ) : Fee.Symbol :=
  (List.range x).reverse.filterMap fun i => do
    let h ← c x i
    if (List.range x).all fun j => decide (i < j → ∀ g ∈ c x j, g < h) then
      some (Outer.entry i h)
    else none

theorem readCol_eq (s : Expr) (x : ℕ) : readCol (cells s.val) x = records (code s) x :=
  R5ZStableEntryY.symbol_eq s x

def returns (c : Cells) (p x : ℕ) : Bool :=
  (List.range p).all fun i => decide (c p i = c x i)

theorem returns_iff (s : Expr) (p x : ℕ) :
    returns (cells s.val) p x = true ↔ (code s).Return p x := by
  simp only [returns,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  have slot (j i : ℕ) : Letter.Slot (code s) i j (cells s.val j i) := R5ZStableEntryY.slot s j i
  constructor
  · intro r h i l
    have a := slot p i
    have b := slot x i
    rw [r i l] at a
    cases e : cells s.val x i <;> rw [e] at a b
    · exact ⟨fun t => (a _ t).elim, fun t => (b _ t).elim⟩
    exact ⟨fun t => Table.lower b.1 (Table.loc t) (a.2 _ t),
      fun t => Table.lower a.1 (Table.loc t) (b.2 _ t)⟩
  intro r i l
  apply Letter.slot_unique (slot p i)
  have b := slot x i
  cases e : cells s.val x i <;> rw [e] at b
  · exact fun g t => b g ((r l).mp t)
  exact ⟨(r l).mpr b.1, fun g t => b.2 g ((r l).mp t)⟩

def symbols (c : Cells) (n : ℕ) := (List.range n).map (readCol c)

theorem suffix (s : Expr) (p : ℕ) :
    (symbols (cells s.val) s.val.length).drop (p+1) = after (code s) p := by
  rw [symbols,← List.map_drop,List.range_eq_range',List.drop_range',Nat.mul_one,Nat.zero_add,
    after,code_n,len,show readCol (cells s.val) = records (code s) from funext (readCol_eq s)]

/-- 候选 (p,d) 只需在返回成立时比较两个已读出的后缀。 -/
def checkPair (c : Cells) (cs : List Fee.Symbol) (n p d : ℕ) : Bool :=
  if 2 ≤ p ∧ 0 < d ∧ p+d < n ∧ returns c p (p+d) = true then
    decide (cs.drop (p+d+1) < (cs.drop (p+1)).map (List.map (moved p d)))
  else true

theorem checkPair_iff (s : Expr) (p d : ℕ) :
    checkPair (cells s.val) (symbols (cells s.val) s.val.length) s.val.length p d = true ↔
      (2 ≤ p → ∀ j, ¬ (code s).Over p d j) := by
  rw [checkPair]
  split
  next h =>
    obtain ⟨a,b,t,r⟩ := h
    have k : p+d < (code s).n := by rw [code_n]; exact t
    have z := Outer.anchor (code_order _) ((returns_iff s _ _).mp r) b k
    unfold Outer.forecast at z
    rw [decide_eq_true_eq,suffix,suffix,← z]
    exact ⟨fun z _ => z,fun z => z a⟩
  next h =>
    refine iff_of_true rfl (fun a j u => h ?_)
    obtain ⟨r,t⟩ := over_root u
    rw [code_n] at t
    exact ⟨a,u.width,t,(returns_iff s _ _).mpr r⟩

def localTest (w : Word) : Bool :=
  let n := w.length
  if n ≤ 4 then true else
    let c := cells w
    let cs := symbols c n
    (List.range n).all fun p => (List.range n).all fun d => checkPair c cs n p d

theorem iff_local (s : Expr) : localTest s.val = true ↔ Failure.Local (code s) 2 := by
  simp only [localTest]
  split
  next short =>
    refine iff_of_true rfl (fun ⦃p d j⦄ a u => ?_)
    have b := u.bound_end
    have l := u.start
    have z := u.width
    rw [code_n,len] at b
    omega
  simp only [List.all_eq_true,List.mem_range,checkPair_iff]
  constructor
  · intro t p d j a u
    have b := (over_root u).2
    rw [code_n,len] at b
    exact t p (by omega) d (by omega) a j u
  exact fun h _ _ _ _ a _ => h a

def shape : Word → Bool
  | 4 :: t => t.all fun i => decide (6 < i)
  | _ => false

theorem iff_shape (w : Word) : shape w = true ↔ HeadShape w := by
  change shape w = true ↔ ∃ t, w = 4 :: t ∧ Above 6 t
  cases w with
  | nil => simp [shape]
  | cons x t =>
    by_cases e : x = 4
    · subst x; simp [shape,Above]
    simp [shape,e]

theorem shape_input {w : Word} (h : HeadShape w) :
    Double w ∧ OmegaY.Canonical.Legal (fullHead w) := by
  obtain ⟨t,rfl,b⟩ := h
  refine ⟨⟨t,rfl,fun i m => lt_trans (by decide) (b i m)⟩,.inr ⟨_,rfl,?_⟩⟩
  rw [List.forall_mem_cons,List.forall_mem_cons]
  exact ⟨by decide,by decide,fun i m => lt_trans (by decide) (b i m)⟩

/-- 先检查首位和尾段下界，再检查补锚词的所有内部返回。 -/
def test (w : Word) : Bool := shape w && localTest (fullHead w)

theorem iff_real {w : Word} : test w = true ↔ R5ZZoneYRun.RealHead w := by
  rw [test,Bool.and_eq_true,iff_shape]
  constructor
  · rintro ⟨h,v⟩
    obtain ⟨d,a⟩ := shape_input h
    exact ⟨⟨d,⟨fullHead w,a⟩,rfl,(iff_local ⟨fullHead w,a⟩).mp v⟩,h⟩
  rintro ⟨⟨_,s,e,v⟩,h⟩
  exact ⟨h,show localTest (1 :: 2 :: w) = true from e ▸ (iff_local s).mpr v⟩

theorem iff_reject {w : Word} : test w = false ↔ ¬ R5ZZoneYRun.RealHead w := by
  rw [← iff_real,Bool.eq_false_iff]

end R5ZRealTestY
