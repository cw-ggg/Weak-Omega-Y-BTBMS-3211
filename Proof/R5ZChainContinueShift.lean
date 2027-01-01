import R5ZChainContinueForest

/-! 切到 4 时，整片森林从新根后一列计秩，恰等于切前删去末根的局部权。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment
open OneY.Normalization (push)
open Ordinal
variable {T V : Table} {p d x i l : ℕ}

theorem slide_peak (v : T.Slide V 4 d T.n) (f : 4 ≤ i) (q : T.Peak x (bare 4 1) i) :
    V.Peak (x+d) (bare (4+d) 1) (i+d) := by
  have k := (v.restrict q.bound).peak (.push (f.trans_lt q.left) _) q
  rw [push_right (f.trans q.left.le),push_right f] at k
  exact k

theorem Arm.shift (o : Arm T p) (v : T.Slide V 4 d T.n) (w : V.n = T.n+d) :
    Arm V (p+d) (4+d) ∧ wt (p+d+2) V = wt (p+2) T := by
  have e := o.begin
  have t := o.length
  obtain ⟨s,r,b⟩ := o.stack
  obtain ⟨u,y,z⟩ := stack_move v (by decide) (by omega) w r b
  have k : p+d+2 = p+2+d := by omega
  refine ⟨⟨by omega,slide_peak v le_rfl o.root,?_,by omega,?_,by rw [k];exact ⟨_,u,y⟩⟩,?_⟩
  · rw [show p+d+1 = p+1+d by omega];exact slide_peak v (by omega) o.tip
  · intro l;rw [k];exact slide_peak v (by omega) (o.first (by omega))
  rw [k,u.value y,exact_cost y,z,r.value b,exact_cost b]

theorem Forest.shift (f : Forest T) (v : T.Slide V 4 d T.n) (w : V.n = T.n+d) :
    wt (5+d) V = wt 5 T := by
  induction f generalizing V with
  | nil m => rw [wt_empty (by omega : V.n ≤ 5+d),wt_empty m.le]
  | @mark T p m q _ ih =>
    have e := q.left
    have k := (Grid.Roll.pre (A:=T) (B:=V) (a:=4) (d:=d) ⟨by decide,w,v⟩ e.le q.bound.le)
    rw [blocked (by omega) (slide_peak v le_rfl q) (by omega : 4+d < 5+d) (by omega),
      blocked m q (by decide : 4 < 5) e,ih k.move k.length]
  | @full T p o _ ih =>
    obtain ⟨u,y⟩ := o.shift v w
    have k := (Grid.Roll.pre (A:=T) (B:=V) (a:=4) (d:=d) ⟨by decide,w,v⟩ o.root.left.le o.root.bound.le)
    rw [show 5+d = 4+d+1 by omega,u.formula,o.formula,y,show 4+d+1 = 5+d by omega,ih k.move k.length]

theorem copies (q : T.Peak p (bare 4 1) 4) (f : Forest (T.take p)) (n : ℕ) :
    wt (5+n*(p-4)) (term q n) = wt 5 (T.take p) := by
  apply f.shift
  · rw [take_n,min_eq_left q.bound.le]
    apply (((((tiles q n).block n le_rfl).restrict (Nat.le_succ _)).source
      ((take_same T p).trans q.down_same.symm))).target (take_same _ _).symm
    intro j h;unfold push border;split <;> omega
  rw [term_n,take_n,min_eq_left q.bound.le,border]

theorem each (q : T.Peak p (bare 4 1) 4) (f : Forest (T.take p)) (b : i ≤ l) :
    wt (5+i*(p-4)) ((term q l).take (p+i*(p-4))) = wt 5 (T.take p) := by
  have e : (term q l).take (border p 4 i) = term q i := by
    rw [term,take_take _ (border_mono _ _ b)]
    exact term_eq q ((tiles q l).lower i b)
      (by rw [size_out];exact (border_mono _ _ b).trans (Nat.le_succ _))
  rw [border] at e;rw [e,copies q f]
end R5ZChainContinue
