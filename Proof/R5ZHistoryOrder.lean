import R5ZHistoryLine
/-! 保留高段的识别与冠的实际间距无关。用有序低列的反证把比较传回上取前。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x w d p z i : ℕ} {A B P R T U : Stack} {a b c : Column} {s Q : List Key}
    {D H F V E G J : Forest} {o y r : ColAddr}

theorem fail_low (n : Noninc (tokens (priceRow z c))) (l : ¬ TestHigh x s z c) : Below x s z c := by
  rw [TestHigh,charge_over] at l
  refine ⟨n,?_,fun t => l (.inr t)⟩
  intro v m
  obtain ⟨i,g⟩ := List.mem_iff_getElem?.mp m
  have t := (List.getElem?_eq_some_iff.mp g).1
  have u : 0 < (priceRow z c).length := by omega
  have f : PhysBT.parent (priceRow z c) 0 = some (priceRow z c)[0].1 := by
    rw [PhysBT.parent,List.getElem?_eq_getElem u];rfl
  have q : PhysBT.parent (priceRow z c) i = some v.1 := by rw [PhysBT.parent,g];rfl
  exact (ordered n f q (Nat.zero_le _)).trans (le_of_not_gt fun k => l (.inl ⟨_,f,k⟩))

theorem order_shift {r : Row Key} (x d : ℕ) (n : Noninc (tokens r)) : Noninc (tokens (moved x d r)) := by
  apply List.pairwise_map.mpr
  apply List.pairwise_map.mpr
  apply (List.pairwise_map.mp n).imp
  intro a b h
  rcases Prod.Lex.le_iff.mp h with l|⟨e,k⟩
  · exact Prod.Lex.le_iff.mpr (.inl ((ker_shiftVal_strictMono _ _) l))
  exact Prod.Lex.le_iff.mpr (.inr ⟨congrArg (shiftVal _ _) e,(kappa_strictMono _ _ _).monotone k⟩)

theorem under_shift (d : ℕ) (l : x ≤ z) (early : Early x s) (b : Below x s z c) :
    Below (x+d) s (z+d) (move x d c) := by
  obtain ⟨n,y,f⟩ := b
  have v := moved_inner d l c
  unfold PhysBT.row at v
  rw [Below,v]
  have eq : shiftVal x d x = x+d := by rw [shiftVal,if_pos le_rfl]
  refine ⟨order_shift _ _ n,?_,?_⟩
  · intro a m
    obtain ⟨u,t,rfl⟩ := List.mem_map.mp m
    exact ((ker_shiftVal_strictMono x d).monotone (y u t)).trans_eq eq
  rintro ⟨i,g,h⟩
  apply f;refine ⟨i,?_,?_⟩
  · intro j k
    have z' := g _ k
    rw [moved_parent] at z'
    obtain ⟨p,u,w⟩ := Option.map_eq_some_iff.mp z'
    rw [(ker_shiftVal_strictMono x d).injective (w.trans eq.symm)] at u;exact u
  rw [moved_due] at h
  apply (fees_lt x d _ _).mp
  rw [fees,early_fixed _ le_rfl early];exact h

theorem two_moves (x d : ℕ) (c : Column) :
    forest [move (x+1) d (move x 1 c)] = forest [move x (1+d) c] := by
  have r := gap_comp d (Nat.le_succ x) le_rfl (forest [c])
  rw [show x.succ-x = 1 by omega,show x.succ+d-x = 1+d by omega,
    Phys.shift_cols,Phys.shift_cols,Phys.shift_cols] at r
  exact r

theorem high_restore (er : Early x s) (base : x ≤ z) (n : Noninc (tokens (priceRow z c)))
    (l : forest [a] ≤ forest [move x 1 c])
    (h : Above (x+1+d) s (z+1+d) (move (x+1) d a)) : TestHigh x s z c := by
  by_contra bad
  have k := under_shift (1+d) base er (fail_low n bad)
  rw [← Nat.add_assoc,← Nat.add_assoc] at k
  have t := shift_le_shift_D3 (x+1) d l
  rw [Phys.shift_cols,Phys.shift_cols,List.map_singleton,List.map_singleton,two_moves] at t
  exact (separate h k).not_ge t

theorem new_high (lt : x < z) (s : List Key) (k : closeLevel z b = P ++ c::U) :
    TestHigh x s (z+P.length+1) c := by
  have get : (closeLevel z b)[P.length]? = some c := by
    rw [k,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  obtain ⟨a,f⟩ := chain_step get
  have bt := next_low f (by simp [Noninc] : Noninc ([] : List Key)) (nil_le_list _)
  rw [PhysBT.send,if_neg (List.not_lt_nil _),BT.g,rest,List.head?_drop,pos,cursor_nil_right] at bt
  exact .inl ⟨_,bt,by omega⟩

end R5Z.History
