import R5SeriesFigureWider

/-! 新域的显式无穷族。两个自由自然数控制外层长度与代换次数。 -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace R5Series.Figure.Nest
open R5PointAnchor (code child)
open R5Series.Ord (Jk V)
open Grid (dbl)
open TBMSY.BTBMS.NER.Raw

def basePoint (K m : ℕ) := next (seed K 1) (m+1)

theorem first_child (k : ℕ) : child (V k 2) 1 = V k 1 := by
  apply R5PointAnchor.code_inj
  apply Scope.cols_inj
  rw [Ord.Vstep,Ord.Vstart,Ord.codeV,TBMS.Native.Expr.columns];rfl

theorem base_last (K m : ℕ) : Last (3+m) (basePoint K m) ∧ Reach K (basePoint K m) := by
  have a : Reach K (basePoint K m) := grandchildren K 0 (m+1)
  refine ⟨⟨by omega,?_,?_,_,a⟩,a⟩
  · rw [basePoint,raw_seed,raw_next,first_child]
    change (code (child (V (K+1) 1) (m+1))).columns.length = _
    rw [Ord.Vcols,List.length_append,List.length_map,List.length_range,Ord.Jcols];rfl
  rw [basePoint,raw_seed,raw_next,first_child]
  change (code (child (V (K+1) 1) (m+1))).columns[3+m]? = _
  have s : (code (child (V (K+1) 1) m)).columns.length = 3+m := by
    rw [Ord.Vcols,List.length_append,List.length_map,List.length_range,Ord.Jcols];rfl
  rw [Ord.Vstep,List.getElem?_append_right s.le,s,Nat.sub_self,List.getElem?_cons_zero,dbl,
    Nat.sub_add_cancel (by omega : 1 ≤ 3+m)];rfl

def sample (K m n : ℕ) := chain (3+(m+1)) (basePoint K (m+1)) (seed K 0) (n+1)

theorem infinite (K m n : ℕ) :
    let q := sample K m n
    Inside K q ∧ ¬ Domain q ∧ q.2.cols.length = (n+1)*(3+(m+1)) + 3 := by
  obtain ⟨b,h⟩ := base_last K (m+1)
  exact extra b h (by omega) n

theorem added {q : Data} {K : ℕ} (g : Inside K q) (r : ¬ Domain q) :
    R5Translator.nested.toOrdinary q.1 = some q.2 ∧ R5Translator.nested.toWeak q.2 = some q.1 ∧
      R5Translator.EqualRank q.1 q.2 ∧ R5Translator.figuresPlus.toOrdinary q.1 = none ∧
      R5Translator.figuresPlus.toWeak q.2 = none := by
  obtain ⟨a,b,d⟩ := pair g
  refine ⟨a,b,d,?_,?_⟩
  · by_contra h
    obtain ⟨x,e⟩ := Option.ne_none_iff_exists'.mp h
    have z := (plus_graph _ _).mp e
    have t : q.2 = x := (d.identify z.pair.2.2).mp rfl
    subst x;exact r z
  by_contra h
  obtain ⟨s,e⟩ := Option.ne_none_iff_exists'.mp h
  have z := (plus_graph _ _).mp ((plus_inverse _ _).mpr e)
  have t : q.1 = s := (d.identify z.pair.2.2).mpr rfl
  subst s;exact r z

theorem new_pairs (K m n : ℕ) :
    let q := sample K m n
    R5Translator.nested.toOrdinary q.1 = some q.2 ∧ R5Translator.nested.toWeak q.2 = some q.1 ∧
      R5Translator.EqualRank q.1 q.2 ∧ R5Translator.figuresPlus.toOrdinary q.1 = none ∧
      R5Translator.figuresPlus.toWeak q.2 = none := by
  exact added (infinite K m n).1 (infinite K m n).2.1

end R5Series.Figure.Nest
