import R5ZChainBillForest

/-! 任意已平移的标记再次被切时，每份的后体仍是同权森林。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue
open OneY.Normalization (push)
variable {T V : Table} {p d x i r n : ℕ}

theorem move_peak (v : T.Slide V r d T.n) (f : r ≤ i) (q : T.Peak x (bare r 1) i) :
    V.Peak (x+d) (bare (r+d) 1) (i+d) := by
  have k := (v.restrict q.bound).peak (.push (f.trans_lt q.left) _) q
  rw [push_right (f.trans q.left.le),push_right f] at k
  simpa only [bare,Addr.map_tip,Addr.map,push_at] using k

theorem move_arm (o : Arm T p r) (l : 2 < r) (v : T.Slide V r d T.n) (w : V.n = T.n+d) :
    Arm V (p+d) (r+d) ∧ wt (p+d+2) V = wt (p+2) T := by
  have e := o.begin
  have t := o.length
  obtain ⟨s,h,b⟩ := o.stack
  obtain ⟨u,y,z⟩ := stack_move v (by omega) (by omega) w h b
  have k : p+d+2 = p+2+d := by omega
  refine ⟨⟨by omega,move_peak v le_rfl o.root,?_,by omega,?_,by rw [k];exact ⟨_,u,y⟩⟩,?_⟩
  · rw [show p+d+1 = p+1+d by omega];exact move_peak v (by omega) o.tip
  · intro m;rw [k];exact move_peak v (by omega) (o.first (by omega))
  rw [k,u.value y,exact_cost y,z,h.value b,exact_cost b]

theorem Grove.shift (f : Grove r T) (l : 2 < r) (v : T.Slide V r d T.n) (w : V.n = T.n+d) :
    Grove (r+d) V ∧ wt (r+d+1) V = wt (r+1) T := by
  induction f generalizing V with
  | nil m => exact ⟨.nil (by omega),by rw [wt_empty (by omega : V.n ≤ r+d+1),wt_empty m.le]⟩
  | @mark T p m q _ ih =>
    have e := q.left
    have k := (Grid.Roll.pre (A:=T) (B:=V) (a:=r) (d:=d) ⟨l,w,v⟩ e.le q.bound.le)
    obtain ⟨g,y⟩ := ih k.move k.length
    refine ⟨.mark (by omega) (move_peak v le_rfl q) g,?_⟩
    rw [blocked (by omega) (move_peak v le_rfl q) (Nat.lt_succ_self _) (by omega),
      blocked m q (Nat.lt_succ_self _) e,y]
  | @full T p o _ ih =>
    obtain ⟨u,y⟩ := move_arm o l v w
    have k := (Grid.Roll.pre (A:=T) (B:=V) (a:=r) (d:=d) ⟨l,w,v⟩ o.root.left.le o.root.bound.le)
    obtain ⟨g,h⟩ := ih k.move k.length
    exact ⟨.full u g,by rw [u.formula,o.formula,y,h]⟩

abbrev rootAt (r p n : ℕ) := r+n*(p-r)

theorem copies (q : T.Peak p (bare r 1) r) (f : Grove r (T.take p)) (l : 2 < r) (n : ℕ) :
    Grove (rootAt r p n) (term q n) ∧ wt (rootAt r p n+1) (term q n) = wt (r+1) (T.take p) := by
  apply f.shift l
  · rw [take_n,min_eq_left q.bound.le]
    apply (((((tiles q n).block n le_rfl).restrict (Nat.le_succ _)).source
      ((take_same T p).trans q.down_same.symm))).target (take_same _ _).symm
    intro j h;unfold push border;split <;> omega
  rw [term_n,take_n,min_eq_left q.bound.le,border]

theorem next_root (l : r < p) (n : ℕ) : rootAt r p (n+1) = border p r n := by
  unfold rootAt;exact (border_succ l n).symm
end R5ZChainBill
