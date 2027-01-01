import R5ZTipStructRead

namespace R5ZTipStruct
open R5Z.Joint (Program)
variable {X Y : Type} {a : Codec X} {b : Codec Y} {f : Pass X Y} {g : Pass Y X}
  {p : Scope X} {q : Scope Y} {m n : ℕ}

/-- 两种预算互不混用。这里的 `fuel` 仅用于内头，按原号头本身选取。 -/
def Pass.ofProgram (small : X → Option Y) (head : Program X Y) (fuel : X → ℕ) : Pass X Y :=
  ⟨small,fun h => head.eval (fuel h) h⟩

theorem Calls.runs {u : X → Option Y} {v : Y → Option X}
    {s : Program X Y} {t : Program Y X} {r : X → ℕ} {k : Y → ℕ} {log : List (X × Y)}
    (c : Calls p q (.ofProgram u s r) (.ofProgram v t k) log) (e : X × Y) (i : e ∈ log) :
    s.Runs e.1 e.2 ∧ t.Runs e.2 e.1 := by
  obtain ⟨_,_,h,j⟩ := c e i
  exact ⟨⟨r _,h⟩,⟨k _,j⟩⟩

theorem Calls.below [LT X] {h : X} {log : List (X × Y)}
    (c : Calls p q f g log) (bound : ∀ x, p.entry x → x < h) :
    ∀ x ∈ log.map Prod.fst, x < h := by
  intro x i
  obtain ⟨e,j,rfl⟩ := List.mem_map.mp i
  exact bound _ (c _ j).1

/-- 临时高名 `[m,m+length)` 与嵌入 atom 自带的旧名不相交。
    允许不同的内头在各自的字典里重复使用这个区间。 -/
theorem Packed.separate {k : Grade} {x h : X} {w : List (Packet X)} {atoms : List (Tip X)}
    (r : Packed a m k x w h atoms)
    (bound : ∀ i ∈ (Tip.even k x w).support a.leaves, i < m) :
    (∀ t ∈ atoms, ∀ i ∈ t.support a.leaves, i < m) ∧
    (∀ j, j < atoms.length → m + j ∈ a.headLeaves h ∧
      m + j ∉ (Tip.even k x w).support a.leaves) := by
  constructor
  · exact fun t v i e => bound i ((r.split i).mpr (.inr (List.mem_flatMap.mpr ⟨t,v,e⟩)))
  · intro j l
    exact ⟨(r.high _ (by omega)).mpr (by omega),fun e => by have := bound _ e; omega⟩

/-- 只需两端各自读写的支撑律。先正算，再从森林支撑推出新总头的真实起点，
    不预设换侧前后总头的支撑相等。 -/
theorem resolve_written [SizeOf X] {h : X} {l : List (Tree X)}
    (law : Law a b f g p q (fresh (a.headLeaves h)))
    (ok : ∀ t ∈ l, p.tree t) (lt : sizeOf l < n)
    (read : ∀ i, i ∈ a.headLeaves h ↔ i ∈ l.flatMap (Tree.support a.leaves)) :
    ∃ log out, resolveTrees a b f h n l = some (log,out) ∧ Calls p q f g log ∧
      ∀ z, (∀ i, i ∈ b.headLeaves z ↔ i ∈ out.flatMap (Tree.support b.leaves)) →
        (∀ i, i ∈ a.headLeaves h ↔ i ∈ b.headLeaves z) ∧
        fresh (a.headLeaves h) = fresh (b.headLeaves z) ∧
        resolveTrees b a g z n out = some (log.map Prod.swap,l) := by
  obtain ⟨u,y,e,d,c,t⟩ := round_forest law ok lt
  refine ⟨u,y,e,c,?_⟩
  intro z write
  have same (i : ℕ) := (read i).trans ((t i).trans (write i).symm)
  exact ⟨same,fresh_eq same,by unfold resolveTrees; rw [← fresh_eq same]; exact d⟩

/- `E` 是同侧普通尾分解后、ε 叶换成有限下标的公共表达式。
   `labels` 对应 cnf 后逐叶取 finiteIndex，`buildLabel` 逐叶取 epsilon 再 expand。 -/
structure TailCode (X E : Type) where
  labels : X → Option E
  buildLabel : E → Option X

variable {E : Type}

def changeValue (s : TailCode X E) (t : TailCode Y E) (x : X) : Option Y :=
  (s.labels x).bind t.buildLabel

/-- 从两侧各自的普通尾读写和叶下标律取得 `Law.small` 所需的一步。 -/
theorem changeValue_round {s : TailCode X E} {t : TailCode Y E} {x : X} {e : E}
    (indices : E → List ℕ) (read : s.labels x = some e) (back : s.buildLabel e = some x)
    (src : ∀ i, i ∈ a.leaves x ↔ i ∈ indices e)
    (dst : ∃ y, t.buildLabel e = some y ∧ t.labels y = some e ∧
      ∀ i, i ∈ b.leaves y ↔ i ∈ indices e) :
    ∃ y, changeValue s t x = some y ∧ changeValue t s y = some x ∧
      ∀ i, i ∈ a.leaves x ↔ i ∈ b.leaves y := by
  obtain ⟨y,put,get,mem⟩ := dst
  exact ⟨y,by simp [changeValue,read,put],by simp [changeValue,get,back],
    fun i => (src i).trans (mem i).symm⟩

end R5ZTipStruct
