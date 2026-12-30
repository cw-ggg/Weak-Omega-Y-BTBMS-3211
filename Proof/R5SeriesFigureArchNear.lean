import R5SeriesFigureArchSucc

/-! 若原出口紧邻双零父号位，复制整段的母项就是原指标后继的完整像。 -/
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
open Fall (Over)

theorem close (k : Anchor K (r+1) r y x) (m : Short K (raw u b)) (l : R b < R x)
    (z0 : All.first x.val.val r = 0) : Loop K (pack (r+1) r (raw y x) (raw u b)) (raw u b)
    (pack (r+1) r (raw y x) (bump (raw u b))) := by
  obtain ⟨v,t,_,e,o,f,_⟩ := input k m l
  obtain ⟨u',b',h,m'⟩ := Zero.real m.bump
  have i := k.live
  have s0 := Zero.bump_rank h
  obtain ⟨w,d,_,e',o',f',_⟩ := input k m' (s0.trans_lt (increase k.active l))
  obtain ⟨r0,j0,n,_,_,d0⟩ := o.at_col i o.early
  have c0 : (code t).columns.take (r+1) = (code x).columns.take (r+1) := by
    nth_rw 1 [o.out];rw [Socket.run];exact List.take_append_of_le_length k.count.ge |>.trans
      (List.take_of_length_le k.count.le)
  have s1 : (cols (raw y x))[r]? = (code t).columns[r]? := by
    change (code x).columns[r]? = _
    rw [← List.getElem?_take_of_lt o.early,← c0,List.getElem?_take_of_lt o.early]
  have a0 := All.left_dbl (s1.trans d0)
  change All.first x.val.val r = _ at a0
  rw [z0] at a0
  subst r0
  have h0 := n.order
  have jz : j0 = 0 := by omega
  subst j0
  have p0 : (code x).columns.take (r+1) = (code t).columns.take r ++ [dbl 0 0] := by
    rw [← c0,List.take_add_one,d0];rfl
  have a := k.shape_at
  have h' := (Zero.lower m).1
  have l0 : w.val.val = v.val.val ++ [Affine.num y.val.val (r+2)+1] := by
    have c := a.positive (by omega)
    rw [a.digits] at c
    change (raw w d).1 = (raw v t).1 ++ [Affine.num (raw y x).1 (r+2)+1]
    rw [← e',← e,← h]
    simp only [pack,bump,Affine.step,List.drop_append_of_le_length h'.le,List.map_append,List.map_singleton,
      List.append_assoc,a.digits,show 2+ (Affine.num (raw y x).1 (r+2)+2)-3=Affine.num (raw y x).1 (r+2)+1 by omega]
  have we : (board w).n = (board v).n+1 := by
    change (OmegaY.Normalization.Scale.code w.val).n = (OmegaY.Normalization.Scale.code v.val).n+1
    rw [code_n,code_n,len,len,l0,List.length_append];rfl
  have t0 : OmegaY.Expansion.Dynamics.take w.val (board v).n = v.val := by
    apply Subtype.ext;change w.val.val.take _ = _
    rw [l0,board,code_n,len,List.take_left]
  obtain ⟨i',_,s2,_,p⟩ := o'.after.succ (o'.local_eq.trans s0)
  obtain rfl : i' = (board v).n := Nat.succ.inj (s2.symm.trans we)
  obtain ⟨_,z1,_⟩ := o.trace
  have w0 : (code t).columns.length > r := (List.getElem?_eq_some_iff.mp d0).1
  rw [e,h,e']
  refine ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,m,by omega,by omega,w0,n,⟨_,f⟩,by rw [← p0];exact o.out,
    o.level,⟨_,z1⟩,⟨⟨f'.image,o'.level.base,f'.attached'⟩,we,by rw [board,← code_take,t0];rfl⟩,p,?_⟩
  rw [o'.out,o.out,← Socket.out_cols,← Socket.out_cols,last_blank s0,Socket.out_snoc,Socket.port_nil,
    TBMS.Native.Expr.columns]

theorem immediate (a : Roof K j r p) (g : 0 < r) (m : Short K q) (l : q.2 < p.2)
    (h : Near j r p) : Loop K (pack j r p q) q (pack j r p (bump q)) := by
  obtain ⟨y,x,rfl,k⟩ := anchor a g
  obtain ⟨u,b,rfl,m⟩ := Zero.real m
  obtain ⟨rfl,e⟩ := h;exact close k m ((Nest.rank_lt _ _).mpr l) e

end
end R5Series.Figure.Gate.Arch
