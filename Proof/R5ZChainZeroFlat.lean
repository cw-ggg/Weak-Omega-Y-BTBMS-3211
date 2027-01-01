import R5ZChainLeafResult

/-! 末尾一列 4 后接若干共用同一底父的 5。截去末个 5 后的各份均保持这种形式。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain.HZY.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (child rho)
open OneY.Normalization (push)
noncomputable section
local notation "B" => R5Series.board
variable {a x i j n h : ℕ} {v t : GeneratedExpr} {T V : Table}

structure Flat (v : GeneratedExpr) (a h : ℕ) : Prop where
  pos : 2 < a
  size : (B v).n = a+1+h
  four : v.val.val[a]? = some 4
  after : ∀ j, a < j → j < (B v).n → (B v).Peak j G a

theorem Flat.length (f : Flat v a h) : v.val.val.length = a+1+h := (code_n _).symm.trans f.size

theorem Flat.word (f : Flat v a h) :
    v.val.val = v.val.val.take a ++ 4 :: List.replicate h 5 := by
  have z := f.pos
  have w : (v.val.val.take a).length = a := by rw [List.length_take,f.length];omega
  apply List.ext_getElem (by simp only [List.length_append,List.length_cons,List.length_replicate,w,f.length];omega)
  intro j l u
  rcases lt_trichotomy j a with d|rfl|d
  · rw [List.getElem_append_left (by omega),List.getElem_take]
  · apply Option.some.inj
    rw [← List.getElem?_eq_getElem,← List.getElem?_eq_getElem,f.four,List.getElem?_append_right w.le,w,Nat.sub_self];rfl
  rw [List.getElem_append_right (by omega)]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem (l:=4 :: List.replicate h 5),w,
    show j-a = j-a-1+1 by omega,List.getElem?_cons_succ,List.getElem?_replicate,
    if_pos (by have := f.length;omega)]
  apply congrArg some
  let s := OmegaY.Expansion.Dynamics.take v.val (j+1)
  have p : (code s).Peak j G a := by
    rw [show code s = _ from code_take v.val _]
    have r := f.after j d (by rw [R5Series.board,code_n];exact l)
    exact ⟨take_bit.mpr ⟨Nat.lt_succ_self _,r.bit⟩,fun b => r.high (take_bit.mp b).2⟩
  have m := Figure.Affine.base (s:=s) (x:=j) (by change (v.val.val.take (j+1)).length = _;rw [List.length_take];omega)
    (by omega : 0 < a) p
  change Figure.Affine.num (v.val.val.take (j+1)) _ = Figure.Affine.num (v.val.val.take (j+1)) _ + 1 at m
  rw [Figure.Affine.num_take _ (Nat.lt_succ_self _),Figure.Affine.num_take _ (by omega),
    Figure.Affine.num,Figure.Affine.num,f.four,List.getElem?_eq_getElem l] at m
  exact m

theorem roll_peak (s : Grid.Roll T V a h) (u : a ≤ i) (p : T.Peak j G i) : V.Peak (j+h) G (i+h) := by
  have l := u.trans_lt p.left
  have y := s.base
  have b := s.carry l.le p.bound (by change 1 ≤ a;omega) p.bit
  rw [push_right u] at b
  refine ⟨b,?_⟩
  intro g k e
  obtain ⟨m,z,q,o,r⟩ := s.back l p.bound e
  obtain rfl := (minG q).antisymm (p.high q).1
  rw [map_left (valid q) (show G.size ≤ a by change 1 ≤ a;omega)] at r
  have d := o.cap.trans (s.move.strict.monotone ((p.high q).2 rfl))
  rw [push_right u] at d;exact ⟨r,fun _ => d⟩

theorem top_four (p : (B v).Peak x G a) (w : (B v).n = x+1) (l : 2 < a)
    (e : v.val.val[a]? = some 4) (n : ℕ) : (child v n).val.val[a+n*(x-a)]? = some 4 := by
  have ax := p.left
  let z := child v n
  let j := a+n*(x-a)
  have m : j < (B z).n := by rw [show B z = _ from R5Series.native v w p n,term_n,border];unfold j;omega
  have r : Same (B v) (B z) x := by rw [show B z = _ from R5Series.native v w p n];exact (term_pre _ _).symm
  have t : col (B z) j = col (B v) a := by
    rw [show B z = _ from R5Series.native v w p n];exact Segment.host p n
  obtain ⟨W,k⟩ := supply (B z) (B z).n
  have y : x ≤ (B z).n := by rw [show B z = _ from R5Series.native v w p n,term_n,border];omega
  have b : j < len z.val := by rw [← code_n];exact m
  have s : a < len v.val := by rw [← code_n];exact ax.trans p.bound
  have d := actual_fee (s:=z.val) (by unfold j;omega : 0 < j) b (List.getElem?_eq_getElem b) k m.le
  have q := actual_fee (s:=v.val) (by omega : 0 < a) s e (k.same r y) ax.le
  change col (code z.val) j = col (code v.val) a at t
  change z.val.val[j]? = _
  rw [List.getElem?_eq_getElem b,← d,t,q]
end
end R5ZChain.HZY.Zero
