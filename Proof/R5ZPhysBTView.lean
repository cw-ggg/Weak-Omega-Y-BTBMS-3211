import R5ZPhysBTChain

/-! 森林中任意深度的一次真实出现，按列、槽下标沿内价下降。 -/
set_option autoImplicit false
namespace R5Z.PhysBT
open BTBMS Scan Closure R5Z.BT

def below (z : ℕ) (c : Column) : Bool :=
  match c with
  | [] => false
  | a :: _ => decide (z ≤ a.1)

def body (z : ℕ) (tail : Stack) : Forest := Tree.node (tail.takeWhile (below z))

theorem shift_cols (w d : ℕ) (F : Forest) :
    (shift w d F).cols = F.cols.map (move w d) := by
  cases F with
  | node cs => exact mapCols_eq_map_D7 _ _

theorem body_move {w z : ℕ} (d : ℕ) (h : w ≤ z) (tail : Stack) :
    body (z+d) (tail.map (move w d)) = shift w d (body z tail) := by
  have e (c : Column) : below (z+d) (move w d c) = below z c := by
    cases c with
    | nil => rfl
    | cons a c =>
      simp only [move,mapCol_eq_map,List.map_cons,below]
      apply decide_eq_decide.mpr
      rw [← show shiftVal w d z = z+d by rw [shiftVal,if_pos h]]
      exact (ker_shiftVal_strictMono w d).le_iff_le
  rw [body,body,shift,Tree.map,mapCols_eq_map_D7]
  congr 1
  induction tail with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons,List.takeWhile_cons,e,List.takeWhile_cons]
    split <;> simp [ih,move]

abbrev Trail := List (ℕ × ℕ)

/-- b 是该价第一列的绝对号。B 依次保存所走过的同层前列与内价宿主。 -/
inductive View : ℕ → Forest → Trail → ℕ → Stack → Column → Forest → Prop where
  | here {b : ℕ} {F : Forest} {j : ℕ} {c : Column} (e : F.cols[j]? = some c) :
      View b F [] j (F.cols.take j) c (body (b+j) (F.cols.drop (j+1)))
  | down {b i k j : ℕ} {F : Forest} {a : Column} {v : ℕ × Forest} {t : Trail}
      {B : Stack} {c : Column} {V : Forest} (e : F.cols[i]? = some a) (f : a[k]? = some v)
      (inner : View (b+(i+1)) v.2 t j B c V) :
      View b F ((i,k)::t) j (F.cols.take (i+1) ++ B) c V

/-- 下标全程不变。后体取到同层底树结束处，包括该处以前所有完整同胞。 -/
theorem View.pull {b w d j : ℕ} {F : Forest} {t : Trail} {B : Stack} {c : Column} {V : Forest}
    (h : w ≤ b) (v : View (b+d) (shift w d F) t j B c V) :
    ∃ U a H, View b F t j U a H ∧ B = U.map (move w d) ∧ c = move w d a ∧ V = shift w d H := by
  induction t generalizing b F B c V with
  | nil =>
    cases v with
    | here e =>
      rw [shift_cols,List.getElem?_map] at e
      obtain ⟨a,u,rfl⟩ := Option.map_eq_some_iff.mp e
      refine ⟨_,_,_,.here u,?_,rfl,?_⟩
      · rw [shift_cols,List.map_take]
      · rw [shift_cols,← List.map_drop,show b+d+j = b+j+d by omega,body_move d (by omega : w ≤ b+j)]
  | cons pair t ih =>
    cases v with
    | @down _ i k _ _ _ _ _ _ _ _ e f inner =>
      rw [shift_cols,List.getElem?_map] at e
      obtain ⟨a,u,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [move,mapCol_eq_map,List.getElem?_map] at f
      obtain ⟨y,s,rfl⟩ := Option.map_eq_some_iff.mp f
      rw [show b+d+(i+1) = b+(i+1)+d by omega] at inner
      obtain ⟨U,r,H,o,rfl,rfl,rfl⟩ := ih (F := y.2) (b := b+(i+1)) (by omega) inner
      refine ⟨_,_,_,.down u s o,?_,rfl,rfl⟩
      rw [shift_cols,List.map_append,List.map_take]

end R5Z.PhysBT
