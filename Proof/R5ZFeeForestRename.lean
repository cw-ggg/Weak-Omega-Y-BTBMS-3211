import R5ZFeeForestStem
/-! 只压掉实际未引用的两段号。保留旧名、底父、树内每个真实位置以及全部地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {u v m f q d r n i j x y k w z : ℕ} {g h : Addr} {a : Item} {b : Side}
    {σ τ : ℕ → ℕ} {W U : Word}

def renameItem (σ : ℕ → ℕ) (a : Item) := entry (σ (ofLex a).1) ((ofLex a).2.map σ)

def rename (σ : ℕ → ℕ) (W : Word) := W.map (List.map (renameItem σ))

theorem rename_comp (σ τ : ℕ → ℕ) (W : Word) : rename σ (rename τ W) = rename (σ ∘ τ) W := by
  simp only [rename,List.map_map,Function.comp_def,renameItem,entry,ofLex_toLex,Addr.map_map];rfl

theorem rename_mono (s : StrictMono σ) : StrictMono (rename σ) := by
  apply map_strict
  apply map_strict
  intro a b t
  apply Prod.Lex.lt_iff.mpr
  rcases Prod.Lex.lt_iff.mp t with y|⟨y,h⟩
  · exact .inl (s y)
  exact .inr ⟨congrArg σ y,Addr.strict s h⟩

theorem Stem.rename_eq (p : Stem A u i j k) (c : ∀ r, LocalName u i k r → σ r = τ r) :
    rename σ (rows A i j) = rename τ (rows A i j) := by
  apply List.map_congr_left
  intro T t
  obtain ⟨x,e,rfl⟩ := List.mem_map.mp t
  obtain ⟨l,h⟩ := List.mem_range'_1.mp e
  have y : x < j := by omega
  apply List.map_congr_left
  intro a b
  rw [renameItem,renameItem,c _ (p.local_id l y b),p.addr_eq c l y ((has _).mp b).bit]

def compact (u i k t : ℕ) := if t ≤ k then t else if t = u then k+1 else k+2+(t-i)

def restore (u i k t : ℕ) := if t ≤ k then t else if t = k+1 then u else i+(t-(k+2))

theorem restore_strict (f : k < u) (s : u < i) : StrictMono (restore u i k) := by
  intro x y l;unfold restore;split_ifs <;> omega

theorem Stem.expansion (p : Stem A u i j k) (s : k < q ∨ d = 0) (t : q ≤ i ∨ d = 0) :
    rename (restore (push q d u) (i+d) k) (rename (compact u i k) (rows A i j)) = run A q d i j := by
  rw [rename_comp]
  change _ = rename (push q d) (rows A i j)
  apply p.rename_eq
  have b := p.before
  have c := p.direct.1.left
  intro x h
  rw [Function.comp_apply]
  unfold compact restore push
  rcases h with h|h|h <;> split_ifs <;> omega

/-- 在同一类名次下使用同一个旧名嵌入。超过该名次的号只保留相对顺序和物理间距。 -/
structure Atlas where
  name : ℕ → ℕ → ℕ
  strict : ∀ k, StrictMono (name k)

def Atlas.extend (σ : Atlas) (k t : ℕ) :=
  if t ≤ k then σ.name k t else σ.name k k + (t-k)

theorem Atlas.mono (σ : Atlas) (k : ℕ) : StrictMono (σ.extend k) := by
  intro x y l
  unfold extend
  split_ifs with x0 y0 y0
  · exact σ.strict _ l
  · have := (σ.strict k).monotone x0;omega
  · omega
  omega

def Atlas.coding (σ : Atlas) (u i k : ℕ) := σ.extend k ∘ compact u i k

def Atlas.tree (σ : Atlas) (A : Table) (u i j k : ℕ) := rename (σ.coding u i k) (rows A i j)

theorem equal_shift (t : Marked A m u v) (z : Marked A f x y)
    (h : Direct A u i) (i0 : i < v) (l : Direct A x j) (j0 : j < y)
    (b : 2 ≤ q) (c : 2 ≤ r) (old : n = 0 ∨ f ≤ r) (matchU : push q d u = push r n x)
    (i1 : absName A m v i = some k) (j1 : absName A f y j = some k)
    (cmp : (records A i).map (moved q d) ≤ (records A j).map (moved r n)) :
    (k/2 < q ∨ d = 0) ∧ (k/2 < r ∨ n = 0) := by
  have a := (t.shape h i0).moved b d
  rw [matchU] at a
  have t0 := mark_le a ((z.shape l j0).moved c n) cmp
  rw [i1,j1,Option.map_some,Option.map_some,Option.some_le_some] at t0
  have := z.bound l j0 j1
  unfold push at t0; split_ifs at t0 <;> omega
end
end R5Z.Fee.Pieces.Forest
