import R5ZPhysBudget
import R5ZPhysBTFinal

/-! (6.8) 末路本列。只要第一次真欠额不晚于本次付款，无需右下限。
    否则从右侧在场的最低孩子条件及真最高上限推出。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {E : Forest} {c o : ColAddr} {i j x z p : ℕ} {R : Row Key} {Q : List Key}
    {A B : Stack} {C u v : Column}

theorem min_at (lt : x < z) (well : Earlier z C) (paid : Pays (priceRow (x+1) v) x (due (priceRow z C) i))
    (a : PhysBT.parent (priceRow z C) i = some p) (l : x ≤ p)
    (deb : ¬Cleared (priceRow z C) (due (priceRow z C) i)) (tail : Stack) :
    forest (closeLevel z C) ≤ shift x (z-x) (forest (v::tail)) := by
  unfold Cleared at deb
  push Not at deb
  obtain ⟨k,m,h⟩ := deb
  apply min_pays lt well paid m h _ tail
  intro eq
  have len := (mark_spec m).1
  obtain ⟨y,g,_⟩ := Option.map_eq_some_iff.mp a
  obtain rfl := due_strict len (List.getElem?_eq_some_iff.mp g).1 eq
  exact ⟨_,a,l⟩

/-- 同层单步强制下界推出本根完整最低链下界。 -/
theorem closed_here (h : Local A (u::B)) (active : Public (A ++ u::B) A.length) :
    forest (closeLevel A.length u) ≤ forest B :=
  h.closed.fill_le (debt (priceRow A.length u)) (P := []) rfl active

/-- 只在右侧第一孩子上用真实最高额限制。 -/
def TopAt (x : ℕ) (u : Column) (D : Forest) : Prop :=
  ∀ j, mark (priceRow x u) = some j → ∀ v L, D = forest (v :: L) →
    ∀ U, bill x U <+: priceRow (x+1) v → U ≤ due (priceRow x u) j

theorem clear_of_top {D : Forest} (h : TopAt x u D) (e : D = forest (v :: B))
    (paid : Pays (priceRow (x+1) v) x Q)
    (skip : ∀ j, mark (priceRow x u) = some j → due (priceRow x u) j ≠ Q) : Cleared (priceRow x u) Q := by
  obtain ⟨U,pre,l⟩ := paid
  intro j m
  exact (l.trans (h j m _ _ e U pre)).lt_of_ne (skip j m).symm

/-- 本列实际标记已到时，只需要原生标准性和实际匹配。 -/
theorem native_due_cut (std : IsStd E) (a : (parents E c)[i]? = some p)
    (path : FPath E c (query E c (i+1)) p x) (r : c.resolve 0 x = some o)
    (eq : (row E c).drop (i+1) = rest (row E o) (query E c (i+1)))
    (deb : ¬Cleared (row E c) (query E c (i+1))) :
    forest (closeLevel (c.num 0) (raw E c)) ≤ shift x (c.num 0-x) (body E o) := by
  obtain ⟨v,L,e,paid,_⟩ := native_budget std a path r eq
  rw [e]
  exact min_at (ColAddr.resolve_lt r) (early_row (std_inL std).1 rfl) paid
    ((parent_row _ _ _).trans a) (fle (std_inL std).1 path) deb _

/-- 余列在较晚处续算。同列真实欠费在 Q 以内的分支不使用额外条件。 -/
theorem native_min_cut (std : IsStd E) (a : (parents E c)[i]? = some p)
    (path : FPath E c (query E c (i+1)) p x) (r : c.resolve 0 x = some o)
    (eq : (row E c).drop (i+1) = rest (row E o) (query E c (i+1)))
    (later : Cleared (row E c) (query E c (i+1)) →
      TopAt x (raw E o) (body E o) ∧
      (∀ j, mark (row E o) = some j → due (row E o) j ≠ query E c (i+1)) ∧
      Local (visible E o) (raw E o :: (body E o).cols) ∧ Public (visible E o ++ raw E o :: (body E o).cols) x) :
    forest (closeLevel (c.num 0) (raw E c)) ≤ shift x (c.num 0-x) (body E o) := by
  by_cases b : Cleared (row E c) (query E c (i+1))
  · obtain ⟨cap,skip,low,pub⟩ := later b
    have rn := ColAddr.resolve_num r
    have h := (std_inL std).1
    have len : (visible E o).length = x := by simp [visible,rn]
    rw [← len] at pub
    have l := closed_here low pub
    rw [len] at l
    obtain ⟨v,L,e,paid,_⟩ := native_budget std a path r eq
    rw [← due_tail (R := row E c) (by
      have u := (List.getElem?_eq_some_iff.mp a).1
      simpa [parents,row,priceRow,raw] using u)] at eq
    unfold row at skip eq
    rw [rn] at skip eq
    exact same_minimum_le (ColAddr.resolve_lt r).le (early_row h rn) (cutQuery_noninc _ _)
      eq.symm (clear_of_top cap e paid skip) b (l.trans_eq (by cases body E o;rfl))
  exact native_due_cut std a path r eq b

end R5Z.Phys
