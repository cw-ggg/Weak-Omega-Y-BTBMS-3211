import R5SeriesFigureArchDouble

/-! 保留原单出口指标的两向平移，以备在落点紧邻出口时整体复制。 -/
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
open Cycle (Deck Copy)

theorem input (k : Anchor K j r y x) (m : Short K (raw u b)) (l : R b < R x) :
    ∃ v t C, pack j r (raw y x) (raw u b) = raw v t ∧ Deck K j r v t b ((code x).columns.take j) ∧
      Bridge K (j+2) (r+2) C (board u) (board v) ∧ b.val.val < t.val.val := by
  obtain ⟨u',v,t,f,g,e,_,n⟩ := k.place m.1.info.1 l
  obtain rfl := (Zero.identified (y:=u') ⟨g.real,g.base,g.attached⟩ m.1 n).symm
  have eq : pack j r (raw y x) (raw u b) = raw v t :=
    Prod.ext (k.mount g (Zero.slice m).2.2) (R4Validity.enc_injective ((place_code k b).trans e.symm))
  have j0 := k.wide
  have d := k.result g (Zero.slice m).2.2 n e
  obtain ⟨v',a,o⟩ := Cycle.context k e m.1.info.1 l
  obtain rfl : v = v' := by
    apply Subtype.ext;apply Subtype.ext
    exact ((show R5Translator.EqualRank v.val.val t.val.val from ⟨_,_,rfl,rfl,d.rank⟩).identify
      (show R5Translator.EqualRank v'.val.val t.val.val from ⟨_,_,rfl,rfl,o.level.rank⟩)).mpr rfl
  refine ⟨_,_,_,eq,o,g,(Nest.rank_lt _ _).mp (lt_of_le_of_ne ?_ ?_)⟩
  · rw [← o.local_eq,← d.rank,← core,wt_all];exact wt_bound _ _
  intro h
  obtain rfl := Anchor.eq_rank h
  have w := congrArg List.length o.out
  rw [Socket.run,List.length_append,List.length_map,k.count] at w;omega

theorem near {d : Cut} {cs : List TBMS.Native.Column} (o : Deck K (r+1) r v t b cs)
    (c : Copy K v t r y x A d) (f : Bridge K (r+1+2) (r+2) C (board u) (board v))
    (m : Short K (raw u b)) : Holds K (raw v t) (raw u b) := by
  obtain ⟨P,tr,_⟩ := o.trace
  obtain ⟨w,rfl⟩ := c.slice.real
  have a : r+2+1 = r+1+2 := by omega
  have w0 := c.word
  rw [a] at w0
  have e := shifted f c.roll (by omega) c.slice
  rw [w0,c.root] at e
  refine ⟨_,_,_,_,_,_,w,d,rfl,rfl,c.step,⟨_,tr,Wave.root_zero tr⟩,m,⟨_,e⟩,c.front,?_⟩
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  have l0 : r < cs.length := by rw [o.size];omega
  have k : r < (code t).columns.length := by rw [o.out,Socket.run,List.length_append];omega
  have s0 := Grid.splice_out (b:=(code x).columns) (j:=(code t).columns.length-r) l0
    (by rw [c.width];omega) r (code b)
  have q : Grid.splice (code x).columns cs r ((code t).columns.length-r) = (code x).columns := by
    rw [Grid.splice,List.drop_eq_nil_of_le o.size.le,List.map_nil,List.append_nil]
  rw [← o.out,Cycle.Copy.count k,q] at s0
  rw [c.cols,Socket.out_cols];exact s0

end
end R5Series.Figure.Gate.Arch
