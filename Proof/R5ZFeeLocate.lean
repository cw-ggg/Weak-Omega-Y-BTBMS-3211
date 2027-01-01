import R5ZFeeBoundary
/-! 首次低接若存在，恰在整段最大副列记录之后。 -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {q r d j x i m : ℕ} {H h g t : Addr}
  {S : List Word} {X U : Word} {s : Symbol}

def unroll (s : Symbol) (S : List Word) := S.flatMap (s :: ·)

theorem Spread.above (u : Spread s S X) : ∀ a ∈ unroll s S, s ≤ a := by
  intro a b
  obtain ⟨L,k,c⟩ := List.mem_flatMap.mp b
  exact (List.mem_cons.mp c).elim Eq.ge (fun t => (u.body _ k _ t).le)

def offset (r : ℕ) (U : Word) := r+2+U.length

structure Segment (A : Table) (r : ℕ) (H : Addr) (S : List Word) (X : Word) : Prop where
  split : after A (r+1) = splice (sep H r) S X
  well : Spread (sep H r) S X

theorem Segment.stay (b : Segment A r H S X) (u : r+1 < x)
    (e : x < offset r (unroll (sep H r) S)) : sep H r ≤ records A x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u
  have z : k < (unroll (sep H r) S).length := by unfold offset at e;omega
  have t : k < (after A (r+1)).length := by
    rw [b.split,splice,List.length_append];exact z.trans_le (Nat.le_add_right _ _)
  have y := real (A:=A) (p:=r+1) t
  simp only [b.split,splice] at y
  change (unroll (sep H r) S ++ X)[k]'_ = _ at y
  erw [List.getElem_append_left z] at y
  change _ ≤ records A (r+1+1+k)
  rw [← y]
  exact b.well.above _ (List.getElem_mem _)

theorem Segment.out (b : Segment A r H S X) (e : offset r (unroll (sep H r) S) < A.n) :
    records A (offset r (unroll (sep H r) S)) < sep H r := by
  let U := unroll (sep H r) S
  have k : U.length < (after A (r+1)).length := by rw [after_len];unfold offset at e;unfold U;omega
  have y := real k
  simp only [b.split,splice] at k y
  change U.length < (U ++ X).length at k
  change (U ++ X)[U.length]'_ = _ at y
  cases X with
  | nil => simp at k
  | cons a W =>
    erw [List.getElem_append_right le_rfl] at y
    simp only [Nat.sub_self,List.getElem_cons_zero] at y
    exact y.symm.trans_lt (b.well.exit _ _ rfl)

theorem early_link (p : LastPaid A r m H) (a : 0 < H.deg) (o : A.Ordered)
    (c : records A i < sep H r) (e : LowLink A r x H ground) (l : r+1 < i) (k : i < x) :
    LowLink A r i H ground := by
  have u : A ground (r+1) i := by
    by_contra n
    obtain ⟨_,_,h,_,t,_⟩ := o k l e.lowest.bit n
    exact h.not_ge (sep_front c t).1
  have b := sep_low p a c u
  refine ⟨⟨⟨_,u⟩,fun ⦃_⦄ v => b.left v.choose_spec⟩,⟨u,b.first⟩,e.low,⟨?_,b.second⟩⟩
  by_contra n
  obtain ⟨j,g,y,_,z,v⟩ := o k (by omega : r < i) e.atRoot.bit n
  have y' := le_antisymm (b.left z) y
  subst j
  exact v (Table.lower e.lowest.bit (Table.loc z) (b.first z))

theorem Segment.locate (b : Segment A r H S X) (p : LastPaid A r m H) (a : 0 < H.deg)
    (o : A.Ordered) (v : Quiet A q r ground (initial H r)) (u : link A r H = some x) :
    x = offset r (unroll (sep H r) S) ∧ LowLink A r x H ground := by
  obtain ⟨⟨t,w⟩,f⟩ := link_iff.mp u
  obtain ⟨rfl,z⟩ := w.under v o
  refine ⟨le_antisymm (le_of_not_gt ?_) (le_of_not_gt fun y => z.not_ge (b.stay w.direct.1.left y)),w⟩
  intro y
  exact y.not_ge (f (early_link p a o (b.out (y.trans (Table.bound w.lowest.bit))) w
    (by unfold offset;omega) y))

/-- 目标的真实退出列只要严格低于副列根，两格上界由字面序推出。 -/
theorem recover_exit (w : Forecast A B q d j) (p : Entry A q d j r m H) (z : 0 < H.deg)
    (k : x ≤ j) (u : LowLink A r x H ground) (v : records A (x+d) < sep H (r+d)) :
    LowLink A (r+d) (x+d) H ground := by
  have e := ground_fixed p
  have b := shift_slot w u.lowest (p.fromQ.trans (Nat.le_succ _)) k
  rw [e,Nat.add_right_comm r 1 d] at b
  have t : A ground (r+d+1) (x+d) := by
    by_contra n
    obtain ⟨_,_,l,_,a,_⟩ := w.through k (Table.lt b.bit) b.bit n
    exact l.not_ge (sep_front v a).1
  rw [← e]
  exact LowLink.move w p k u (by rw [e];exact sep_low p.right z v t)

end
end R5Z.Fee
