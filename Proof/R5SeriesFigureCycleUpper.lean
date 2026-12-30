import R5SeriesFigureCycleJump

/-! 由一个具体母项给出全部迭代块及其上确界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Series.Figure.Gate.Cycle
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Grid (Trace dbl Stamp)
open Layer (Points)
open Fall (Over four Step)
open Nest (Level Matched)
open Affine (num)
open Wave (peak)
variable {K j n a u m : ℕ} {v y w : GeneratedExpr} {z x t : Cut} {p s : Data}

def top (s : Data) := (s.1 ++ [5],BTBMS.Tree.node (s.2.cols ++ [[(s.2.cols.length-2,.empty)]]))

theorem top_cols (s : Data) : cols (top s) = cols s ++ [R5PointAnchor.bare (width s-2+1)] := by
  rw [top,cols,R4Validity.columns,BTBMS.Tree.cols,List.map_append,← R4Validity.columns,Nest.Floor.wide]
  simp only [R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty];rfl

noncomputable section
namespace Source
variable (b : Source K v z a u y x)
include b

theorem value (n : ℕ) : iterate (raw v z) n = raw (OmegaY.PTO.child y n) (child x n) := by
  induction n with
  | zero =>
    have k : v = OmegaY.PTO.child y 0 := by
      apply Subtype.ext;apply code_injective
      change board v = board _;rw [native y b.over.size b.head,b.ground]
    have h : z = child x 0 := by
      apply Subtype.ext;apply Subtype.ext;apply R4Validity.enc_injective
      exact TBMSY.BTBMS.NER.Raw.Scope.cols_inj b.repetition.1.symm
    exact congrArg₂ raw k h
  | succ n ih =>
    obtain ⟨_,_,e⟩ := b.step n
    rw [iterate_succ,ih,e.value]

theorem lifted : Trace (board y) (code x).columns (Classical.choose b.trace) := by
  obtain ⟨c,f⟩ := Classical.choose_spec b.trace
  have l := b.block.live
  have m := b.over.size
  have d : Layer.After (board y) (board v).n a := by
    refine ⟨l,b.head.left,fun {i} z h => ?_,?_⟩
    · obtain rfl : i = (board v).n := by omega
      exact b.head.bit
    intro g i j _ z e
    have := bound e
    obtain rfl : j = (board v).n := by omega
    have q := ((b.head.high e).1).antisymm (minG e)
    exact ⟨q,(b.head.high e).2 q⟩
  obtain ⟨k,r,t,_⟩ := Nest.Floor.one_exists K
  have e : wt (board v).n (board y) = R k := by
    rw [wt_blank m le_rfl (fun l h => l.not_gt (Table.lt h)),wt_empty (by rw [take_n];omega),
      Order.succ_eq_add_one,zero_add,t]
  have a0 := Trace.part (A:=board y) (by omega : (board v).n ≤ (board y).n)
    (by rw [b.over.front];exact c) d f e
  rw [b.col]
  rw [r,Socket.run,TBMS.Native.one,TBMS.Native.Expr.columns,TBMS.Native.Expr.columns,List.nil_append,
    List.map_cons,List.map_nil,Socket.port_nil] at a0;exact a0

theorem upper : Level K (board y) x := by
  have w := b.block.live
  have h := b.block.word
  exact ⟨by rw [← take_take _ (by omega : 5 ≤ (board v).n),b.over.front,b.level.front],
    b.lifted.chain,b.over.slice.attached,Grid.solve _ b.lifted rfl⟩

theorem digit : num v.val.val a = 4 := by
  let d : GeneratedExpr := ⟨_,v.property.take (a+1)⟩
  have c : board d = (board v).take (a+1) := code_take _ _
  have w := b.block.word
  have h := b.block.live
  have l : d.val.val.length = a+1 := by rw [← show (board d).n = d.val.val.length from code_n _,c,take_n];omega
  have f : Stamp (board d) a 2 2 := by rw [c];exact b.block.stamp.same (take_same _ _ (Nat.lt_succ_self _)).symm
  have g : Digit.Base d.val := fun {_ _} u => by
    have k := Table.lt u
    have m : Cross (board d) 2 1 := by rw [c];exact (Classical.choose_spec b.trace).1.cross.take _
    exact (m k le_rfl u).1
  have e := All.initial (s:=d.val) l f g
  rw [top_two (by rw [c];exact b.level.attached.take _) (f.peak.left.trans f.peak.bound)] at e
  rw [← Affine.num_take _ (Nat.lt_succ_self a)];exact e

theorem top_eq : top (raw v z) = raw y x := by
  have f : y.val.val.take (board v).n = v.val.val := by
    have l : OmegaY.Expansion.Dynamics.take y.val (board v).n = v.val := by
      apply code_injective;rw [code_take];exact b.over.front
    exact congrArg Subtype.val l
  have e : y.val.val.length = (board v).n+1 := (code_n _).symm.trans b.over.size
  have k := b.block.live
  have h := Affine.base (s:=y.val) e (by omega : 0 < a) b.head
  rw [← Affine.num_take _ b.head.left,f,b.digit] at h
  have t := All.take_digit (by omega : (board v).n < y.val.val.length)
  rw [← e,List.take_length,f,h] at t
  refine Prod.ext t.symm (All.cols_inj (p:=top (raw v z)) (q:=raw y x) ?_)
  rw [top_cols];change _ ++ [R5PointAnchor.bare ((code z).columns.length-2+1)] = (code x).columns
  rw [b.col,b.block.count,Nat.add_sub_cancel];rfl

end Source
end

theorem Loop.jump (h : Loop K s) (n : ℕ) : Jump K (iterate s n) := by
  obtain ⟨_,_,_,_,_,_,rfl,b⟩ := h
  obtain ⟨_,_,k⟩ := b.step n
  exact ⟨_,_,_,_,_,_,b.value n,k⟩

theorem Loop.upper (h : Loop K s) : Matched K (top s) := by
  obtain ⟨_,_,_,_,_,_,rfl,b⟩ := h;exact ⟨_,_,b.top_eq,b.upper⟩

theorem Loop.children (h : Loop K s) (n : ℕ) : next (top s) n = iterate s n := by
  obtain ⟨_,_,_,_,_,_,rfl,b⟩ := h
  rw [b.top_eq,raw_next,b.value]

theorem Loop.limit (h : Loop K s) : ∃ y x, top s = raw y x ∧
    (∀ n, iterate s n = raw (OmegaY.PTO.child y n) (child x n)) ∧ R x = ⨆ n, R (child x n) := by
  obtain ⟨_,z,_,u,_,x,rfl,b⟩ := h
  refine ⟨_,_,b.top_eq,b.value,R5PointAnchor.rank_limit ?_⟩
  refine ⟨code z,.nil,u+1,.nil,?_⟩
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [b.col,TBMS.Native.Expr.columns];rfl

end R5Series.Figure.Gate.Cycle
