import R5WBodiesSibling
import R5WBodiesClosed

/-! Comparison of any two distinct children with the same first parent,
issued on a common row. The intervening siblings are recovered from the forest. -/
set_option autoImplicit false
namespace R5WBodies
open BTBMS BTBMS.Scan BTBMS.Closure R5KRank
variable {E : Forest} {r t a c : ColAddr} {π : List (Nat × Nat)} {i j : Nat}

theorem above (h : Under E r t) (ne : t ≠ r) (step : up E t = some a) : Under E r a := by
  rcases Relation.ReflTransGen.cases_head h with e|⟨_,p,w⟩
  · exact (ne e).elim
  exact Option.some.inj (p.symm.trans step) ▸ w

theorem previous (src : InL E) (g : Under E r ⟨π,j⟩)
    (mem : (⟨π,j⟩ : ColAddr) ∈ E.colAddrs)
    (low : r.num 0 < ColAddr.num 0 ⟨π,i⟩) (h : i ≤ j) :
    (⟨π,i⟩ : ColAddr) ∈ blockCols E r := by
  induction j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; exact block_mem.mpr ⟨mem,g⟩
  | succ j ih =>
    rcases h.eq_or_lt with rfl|l
    · exact block_mem.mpr ⟨mem,g⟩
    rcases Relation.ReflTransGen.cases_head g with e|⟨_,p,w⟩
    · rw [← e] at low; simp only [ColAddr.num] at low; omega
    exact ih (Under.trans w (before_under src mem p)) ((Tree.mem_colAddrs_iff ..).mpr
      (onStack_colAt ((Tree.mem_colAddrs_iff ..).mp mem) (.inr ⟨rfl,Nat.lt_succ_self _⟩))) (by omega)

theorem boundary (src : InL E) (mem : a ∈ E.colAddrs) (p : up E a = some r)
    (next : (⟨a.path,stop E a⟩ : ColAddr) ∈ blockCols E r) :
    up E ⟨a.path,stop E a⟩ = some r := by
  let n := stop E a
  have l : a.col < n := row_stop src mem
  have lt := up_lt p
  obtain ⟨mn,under⟩ := block_mem.mp next
  rcases Relation.ReflTransGen.cases_head under with e|⟨b,s,v⟩
  · rw [← e] at lt; simp only [ColAddr.num] at lt; unfold n at l; omega
  have prev : Under E b ⟨a.path,n-1⟩ := before_under src
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]; exact mn)
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]; exact s)
  have h := (block_mem.mp ((row_iff (a := a) (j := n-1) src).mpr
    ⟨by omega,show n-1 < n by omega⟩)).2
  rcases Under.comparable h prev with g|g
  · have k := (row_iff src).mp (block_mem.mpr ⟨mn,.head s g⟩)
    exact (lt_irrefl _ k.2).elim
  rcases Relation.ReflTransGen.cases_head g with e|⟨_,q,d⟩
  · rw [← e] at s
    exact (lt_irrefl _ ((row_iff src).mp (block_mem.mpr ⟨mn,.single s⟩)).2).elim
  obtain rfl := Option.some.inj (q.symm.trans p)
  rcases Relation.ReflTransGen.cases_head d with e|⟨_,w,u⟩
  · rwa [e]
  exact ((Under.le v).not_gt ((Under.le u).trans_lt (up_lt w))).elim

theorem sameParent (std : IsStd E) {a : ColAddr} (ma : a ∈ E.colAddrs) (mc : c ∈ E.colAddrs)
    (pa : up E a = some r) (pc : up E c = some r) (same : c.path = a.path) (l : a.col ≤ c.col) :
    complete E c ≤ complete E a := by
  have src := std_inL std
  rcases l.eq_or_lt with e|lt
  · have eq : c = a := by cases a; cases c; congr; exact e.symm
    rw [eq]
  let n := stop E a
  have lo : a.col < n := row_stop src ma
  have hi : n ≤ c.col := by
    by_contra! fail
    have u := (block_mem.mp ((row_iff (a := a) (j := c.col) src).mpr ⟨lt.le,fail⟩)).2
    rw [← same] at u
    exact (up_lt pa).not_ge (Under.le (above u (fun e => lt.ne (congrArg ColAddr.col e.symm)) pc))
  have mid : (⟨a.path,n⟩ : ColAddr) ∈ blockCols E r := by
    rw [← same]
    apply previous src (.single pc) mc _ hi
    have low := up_lt pa
    simp only [ColAddr.num,same] at low ⊢; omega
  have pn := boundary src ma pa mid
  have mn := (block_mem.mp mid).1
  refine (sameParent std mn mc pn pc same hi).trans (adjacent std ma mn rfl rfl ?_)
  intro q v
  rw [up,v,Option.bind_some] at pn
  rw [← ColAddr.resolve_num pn]; exact up_lt pa
termination_by c.col - a.col
decreasing_by change c.col - n < c.col - a.col; omega
end R5WBodies
