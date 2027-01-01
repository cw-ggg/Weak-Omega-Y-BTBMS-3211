import R5ZChainZeroLedger

/-! 在 Payment.simulate 的三种真实应对中同步保留供体条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZChain.HZY.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open TBMS.Native (Expr Column)
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open Ordinal
open Segment Payment
noncomputable section
variable {T V : Table} {a x g j i n : ℕ} {s : List ℕ} {b : Expr} {z t y : Cut}

theorem track {W : Segment.State} (q : Segment.Valid T s) (m : Cover g T s (code z))
    (r0 : Ledger j (code z) s.length) (e : Segment.Step W (T,s)) : ∃ t : Cut, R t < R z ∧ Cover g W.1 W.2 (code t) ∧ Ledger j (code t) W.2.length := by
  cases e with
  | erase w =>
    obtain ⟨b,y,d,_,_,u,f,_⟩ := expose m
    have p : R4Prefix.Path b (code z) := by
      apply R4Prefix.columns (R5PointAnchor.gen _);rw [f,Expr.columns];exact List.prefix_append _ _
    obtain ⟨v,r,l⟩ := R5PointAnchor.of_path p
    refine ⟨v,l.lt_of_ne ?_,by rw [r];exact d,?_⟩
    swap
    · rw [r];rw [f] at r0;exact r0.pop
    intro j;have a := congrArg R5PointAnchor.code (Height.ordinal_eq j);rw [f,r] at a
    have := congrArg (fun t => t.columns.length) a;simp [Expr.columns] at this
  | @inside _ V a s h =>
    obtain ⟨b,y,d,p,v,r⟩ := expose m
    have l : Order.succ (mass V a) < R y := by rw [v];exact Order.succ_lt_succ (lt_wt h)
    obtain ⟨j1,l'⟩ := Height.obtain_rank l
    obtain ⟨t,f,k⟩ := pay (z:=z) (x:=y) r p (l'.trans_lt l) 0
    have keep : Ledger j (code t) (s.length+1) := by
      obtain ⟨c,w,_⟩ := r;rw [w] at r0
      obtain ⟨cs,u,k,h⟩ := k
      exact r0.pop.add (by rw [u,TBMSY.Band.list_columns]) k h
    obtain ⟨u,⟨c,w,h'⟩,i,b'⟩ := restart k
    have r' := b'.eq_of_length (by omega)
    obtain rfl := TBMSY.BTBMS.NER.Raw.Scope.cols_inj r'
    refine ⟨t,f,?_,keep⟩;rw [w];exact .cons (by rw [(Segment.fixed h).1];exact d) p l' h'
  | @outside _ x a s w p n =>
    cases q;rename_i b0 _ c _
    obtain ⟨b,y,d,o,v,r⟩ := expose m
    have l : Order.succ (mass (T.take x) a) < R y := by
      rw [v];exact Order.succ_lt_succ (wt_take p.left p.bound)
    obtain ⟨j1,l'⟩ := Height.obtain_rank l
    obtain ⟨t,f,cs,u,k,h⟩ := pay (z:=z) (x:=y) r o (l'.trans_lt l) n
    refine ⟨t,f,?_,?_⟩
    · rw [u];exact place p c b0 d o l' k h
    obtain ⟨v,w,_⟩ := r;rw [w] at r0
    dsimp only;rw [count]
    exact r0.pop.add (by rw [u,TBMSY.Band.list_columns]) k h

end
end R5ZChain.HZY.Zero
