import R5ZChainArmsChain

/-! 从一个固定的 C[5] 出发的两次降价，给出每个 n,m 的初始纯图。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open TBMS.Native TBMSY.BTBMS.NER WeakE.Cover WeakE.Cover.Search
open R5ZChain.HZY
open WeakE (Segment)
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open R5Series (board)
variable {X Y : Segment} {x c p i j n k : ℕ} {w : List Letter} {z : Cut}

structure Actual (X : Segment) (z : Cut) (x : ℕ) : Prop where
  same : X.val = code z
  chain : Chain X x
  pre : (Cap.prefixB 1).columns <+: X.val.columns

theorem old_prefix (e : ∀ i, i < x → Y.val.columns[i]? = X.val.columns[i]?) (p : 2 ≤ x)
    (r : (Cap.prefixB 1).columns <+: X.val.columns) : (Cap.prefixB 1).columns <+: Y.val.columns := by
  have u : Y.val.columns.take 2 = X.val.columns.take 2 := by
    apply List.ext_getElem?;intro i;rw [List.getElem?_take,List.getElem?_take];split
    · exact e i (by omega)
    rfl
  have h := r.take 2
  rw [List.take_of_length_le (by rw [Cap.size] : (Cap.prefixB 1).columns.length ≤ 2),← u] at h
  exact h.trans (List.take_prefix _ _)

theorem pop (d : Actual X z (x+1)) (l : 2 ≤ x) : ∃ Y t, Actual Y t x ∧ R t < R z ∧
    ∀ i, i ≤ x → Y.val.columns[i]? = X.val.columns[i]? := by
  have o := d.chain.1
  obtain ⟨Y,_,s,v,h⟩ := delete d.chain.2.1 (by omega)
  have u : Y.val.columns.length = x+1 := by omega
  have p : Y.val.columns = X.val.columns.take (x+1) := by
    apply List.ext_getElem?;intro i;rw [List.getElem?_take];split
    · exact h _ (by omega)
    exact List.getElem?_eq_none (by omega)
  have path : R4Prefix.Path Y.val (code z) := by
    apply R4Prefix.columns (R5PointAnchor.gen _);rw [p,d.same];exact List.take_prefix _ _
  obtain ⟨t,g,w⟩ := R5PointAnchor.of_path path
  refine ⟨Y,t,⟨g.symm,⟨u,s,fun j b k => past (d.chain.2.2 j b (by omega)) (fun _ e => h _ (by omega))⟩,
    old_prefix h (by omega) d.pre⟩,w.lt_of_ne ?_,fun _ e => h _ (by omega)⟩
  intro q
  rw [d.same,← Height.ordinal_eq q,g] at o;omega

theorem advance (d : Actual X z x) (l : 3 < x) (m : 2 < c) (h : Route X guardPrice x c)
    (n : ℕ) : ∃ Y t, Actual Y t (x+(n+1)*(x-c)-1) ∧ R t < R z ∧ Response X Y x c (n+1) top := by
  obtain ⟨Y,r⟩ := respond (budget_guard l) d.chain.2.1 d.chain.1 h (Nat.succ_pos n)
  obtain ⟨t,g,w⟩ := Height.written d.same.symm r.path
  exact ⟨Y,t,⟨g.symm,chain_step d.chain r m,old_prefix r.keep (by omega) d.pre⟩,w,r⟩

theorem first_row (n : ℕ) : ∃ Y t, Actual Y t (4+n*2) ∧ R t < R (child C 5) ∧
    Route Y guardPrice (4+n*2) (3+n*2) := by
  obtain ⟨X,e,h,r⟩ := start
  have d : Actual X (child C 5) 5 := by
    refine ⟨e,h,?_⟩
    rw [e,Cap.grow 4,Expr.columns];exact (Zero.starts 1).trans (List.prefix_append _ _)
  have a : Route X guardPrice 4 3 := weaken (.single (cap_head e (by decide : 3 < 5)))
    (List.cons_lt_cons_self.mpr (List.nil_lt_cons _ _)).le
  cases n with
  | zero =>
    obtain ⟨Y,t,f,k,v⟩ := pop d (by decide)
    exact ⟨_,_,f,k,past a v⟩
  | succ n =>
    obtain ⟨Y,t,f,k,v⟩ := advance d (by decide) (by decide) r n
    rw [show 5+(n+1)*(5-3)-1=4+(n+1)*2 by omega] at f
    have m : Small guardPrice 3 := fun z h => by rw [List.mem_singleton.mp h];exact Cap.legal (by decide)
    have y := v.carry le_rfl (by decide) m a
    refine ⟨_,_,f,k,weaken y ?_⟩
    change [Cap.label 3] ≤ [Cap.label (3+(n+1)*2)]
    exact (List.cons_lt_cons_iff.mpr (.inl (label_lt.mpr (by omega)))).le

theorem entry (n m : ℕ) : ∃ Y t, Actual Y t (3+n*2+m) ∧ R t < R (child C 5) := by
  obtain ⟨X,z,d,k,l⟩ := first_row n
  cases m with
  | zero =>
    rw [show 4+n*2 = 3+n*2+1 by omega] at d
    obtain ⟨Y,t,f,v,_⟩ := pop d (by omega)
    exact ⟨Y,t,f,v.trans k⟩
  | succ m =>
    obtain ⟨Y,t,f,v,_⟩ := advance d (by omega) (by omega) l m
    rw [show 4+n*2-(3+n*2)=1 by omega,mul_one,show 4+n*2+(m+1)-1=3+n*2+(m+1) by omega] at f
    exact ⟨Y,t,f,v.trans k⟩
end R5ZChainArms
