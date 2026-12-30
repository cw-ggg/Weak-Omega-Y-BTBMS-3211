import R5SeriesFigureArchLoop

/-! 相邻闭段指标之间，后继像的第零孩子恰是当前像，其后逐次重复当前闭段。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series.Figure.Gate.Arch
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Level (Slice)
open Grid (Trace Roll Stamp dbl)
open Layer (Points After)
open Nest (Level Bridge Matched)
open Fall (Step Mark four)
open OneY.Normalization (push)
variable {K j r i n a d e h : ℕ} {v y u w : GeneratedExpr} {z x t b : Cut}
  {A B C D : Table} {p q s : Data}
noncomputable section
variable {u' w' y' : GeneratedExpr} {x' b' t' : Cut}

theorem next_word (s : Data) (d0 : Short K q) : (roof s (bump q)).1 = (roof s q).1 ++ [5] := by
  have l := (Zero.lower d0).1
  simp only [roof,bump,List.drop_append_of_le_length l.le,List.map_append,List.map_singleton,List.append_assoc]

theorem tail (f : Link K v z y x u b w t) (g : Link K v z y' x' u' b' w' t')
    (e : bump (raw u b) = raw u' b') :
    Fall.Over K (board w') (board w) ∧ (board w').Peak (board w).n G (board v).n ∧
      (code t').columns = (code t).columns ++ [R5PointAnchor.bare ((code z).columns.length+1)] := by
  have d0 := Zero.bump_rank e
  obtain ⟨i,_,n,_,p0⟩ := g.after.succ (g.rank.trans d0)
  have y0 : w'.val.val = w.val.val ++ [5] := by
    have r0 := next_word (raw v z) f.cap
    rw [e,g.eq,f.eq] at r0;exact r0
  have we : (board w').n = (board w).n+1 := by
    change (OmegaY.Normalization.Scale.code w'.val).n = (OmegaY.Normalization.Scale.code w.val).n+1
    rw [code_n,code_n,len,len,y0,List.length_append];rfl
  obtain rfl : i = (board w).n := Nat.succ.inj (n.symm.trans we)
  have t0 : OmegaY.Expansion.Dynamics.take w'.val (board w).n = w.val := by
    apply Subtype.ext
    change w'.val.val.take _ = _
    rw [y0,board,code_n,len,List.take_left]
  have h : code x' = code x := g.step.col.trans f.step.col.symm
  obtain ⟨_,k⟩ := g.bridge
  exact ⟨⟨⟨k.image,g.level.base,k.attached'⟩,we,by rw [board,← code_take,t0];rfl⟩,p0,
    by rw [g.out,f.out,h,last_blank d0,Socket.out_snoc,Socket.port_nil,TBMS.Native.Expr.columns]⟩

theorem link_loop (f : Link K v z y x u b w t) (g : Link K v z y' x' u' b' w' t')
    (e : bump (raw u b) = raw u' b') : Source K u b (board v).n (code z).columns.length w t w' t' := by
  obtain ⟨o,p0,l⟩ := tail f g e
  obtain ⟨_,a,_⟩ := f.strong
  have i := f.step.over.size
  have s0 : (code t).columns = Socket.run ((code z).columns ++ [dbl 0 0]) (code z).columns.length (code b) := by
    rw [f.out,f.step.col,Socket.out_cols,TBMS.Native.Expr.columns];rfl
  refine ⟨f.cap,f.after.root,by have := f.step.base.fixed.ready.1;omega,
    by rw [s0,Socket.run,List.length_append,List.length_append,List.length_singleton];omega,
    f.step.mark.same ?_,by rw [← i];exact f.bridge,?_,f.level,⟨_,a⟩,o,p0,l⟩
  · intro h i0
    rw [← f.front];exact take_same _ _ f.after.early
  have r0 : (code t).columns.take (code z).columns.length = (code z).columns := by
    rw [s0,Socket.run,List.append_assoc,List.take_left]
  rw [r0]
  exact s0

theorem succ (f : Holds K s (bump q)) (h : Short K q) : Loop K (roof s q) q (roof s (bump q)) := by
  obtain ⟨u,b,rfl,h⟩ := Zero.real h
  obtain ⟨v,z,y',x',u',b',w',t',rfl,e,g⟩ := f
  have l := Zero.bump_rank e
  obtain ⟨w,t,k⟩ := g.down h ((Order.lt_succ _).trans_eq l.symm).le
  rw [e,g.eq,k.eq]
  exact ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,link_loop k g e⟩

end
end R5Series.Figure.Gate.Arch
