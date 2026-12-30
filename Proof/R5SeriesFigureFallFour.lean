import R5SeriesFigureFallBase

/-! 下一个 ε 点在两侧的直接地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Series.Figure.Gate.Fall
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (child code)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Grid (Trace Stamp dbl)
open Layer (Points)
open Nest (Level Matched)
open Affine (num)
variable {K j r a m n : ℕ} {y v u b : GeneratedExpr} {x z t d : Cut} {p q s : Data}

def four (s : Data) : Data := (s.1 ++ [4],.node (s.2.cols ++ [[(0,.empty),(0,.empty)]]))

theorem four_cols (s : Data) : cols (four s) = cols s ++ [dbl 0 0] := by
  rw [cols,four,R4Validity.columns,BTBMS.Tree.cols,List.map_append,← R4Validity.columns]
  simp only [R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty];rfl

noncomputable section

structure Step (K : ℕ) (v : GeneratedExpr) (z : Cut) (y : GeneratedExpr) (x : Cut) : Prop where
  base : Level K (board v) z
  over : Over K (board y) (board v)
  mark : Stamp (board y) (board v).n 2 2
  col : code x = (code z).snoc R5PointAnchor.duo
  level : Level K (board y) x

theorem Base.step (m : Base K v z) : ∃ y x, Step K v z y x := by
  obtain ⟨P,c,t⟩ := m.trace
  obtain ⟨A,x,e,g,b⟩ := m.double
  obtain ⟨y,rfl⟩ := e.slice.real
  have w : 5 ≤ (board v).n := by
    have h := congrArg Table.n m.level.front;rw [take_n,begin_n (by omega)] at h;omega
  have tr := Trace.mark e.size (e.slice.cross (by decide : 0 < 1))
    (show Trace ((board y).take (board v).n) (code z).columns P by rw [e.front];exact c) g t t
  refine ⟨_,_,m.level,e,g,TBMSY.BTBMS.NER.Raw.Scope.cols_inj b,?_,tr.chain,e.slice.attached,Grid.solve _ tr b⟩
  rw [← take_take _ w,e.front,m.level.front]

theorem Step.eq (k : Step K v z y x) : four (raw v z) = raw y x := by
  have e : v.val.val = y.val.val.take (board v).n := by
    change v.val.val = (OmegaY.Expansion.Dynamics.take y.val (board v).n).val
    apply congrArg Subtype.val
    apply code_injective;rw [code_take];exact k.over.front.symm
  have l : y.val.val.length = (board v).n+1 := (code_n _).symm.trans k.over.size
  have f : Digit.Base y.val := fun {_ _} b => (k.over.slice.cross (by decide : 0 < 1) (Table.lt b) le_rfl b).1
  have m := All.initial (s:=y.val) l k.mark f
  rw [top_two k.level.attached (k.mark.peak.left.trans k.mark.peak.bound)] at m
  have h := All.take_digit (by omega : (board v).n < y.val.val.length)
  rw [← l,List.take_length,m] at h
  refine Prod.ext ?_ (All.cols_inj (p:=four (raw v z)) (q:=raw y x) ?_)
  · change v.val.val ++ [4] = _;rw [e];exact h.symm
  rw [four_cols];change _ = (code x).columns;rw [k.col,TBMS.Native.Expr.columns];rfl

theorem Step.rank (k : Step K v z y x) : R x = OneY.PairPTO.epsilonAbove (R z) :=
  R5PointAnchor.double_rank k.col k.base.fixed.ready k.base.fixed.fixed

theorem Floor.matched (a : Floor K s) : Matched K s ∧ Matched K (four s) := by
  obtain ⟨v,z,rfl,b⟩ := a;obtain ⟨y,x,k⟩ := b.step
  exact ⟨⟨_,_,rfl,b.level⟩,⟨_,_,k.eq,k.level⟩⟩

theorem Floor.rank (a : Floor K s) :
    ∃ v z y x, s = raw v z ∧ four s = raw y x ∧ R x = OneY.PairPTO.epsilonAbove (R z) := by
  obtain ⟨v,z,rfl,b⟩ := a;obtain ⟨y,x,k⟩ := b.step
  exact ⟨_,_,_,_,rfl,k.eq,k.rank⟩

theorem lower (s : Data) {h : ℕ} (g : 4 < h) : (four s).1 < s.1 ++ [h] := by
  exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (.rel g) s.1)

theorem low (a : Roof K j r p) (h : 0 < r) (b : Occupied K j r p s) : (four s).2 < p.2 := by
  obtain ⟨q,d,l,rfl⟩ := b
  have k := under_bump a h d l
  have w : Short K q := ⟨d,l.trans (All.double a.good).below⟩
  obtain ⟨m,e⟩ := occupy a h w.bump.1 k
  have n : (pack j r p (bump q)).1 = (pack j r p q).1 ++ [num p.1 (j+2)-1] := by
    have t := (Zero.lower w).1
    have f := a.positive h
    simp only [pack,bump,Affine.step,List.drop_append_of_le_length t.le,List.map_append,List.map_singleton,
      List.append_assoc,show 2+num p.1 (j+2)-3 = num p.1 (j+2)-1 by omega]
  apply lt_trans _ e
  have v := (floor a h (show Occupied K j r p (pack j r p q) from ⟨_,d,l,rfl⟩)).matched.2.rank
  apply (lt v m.rank).mp
  rw [n];exact lower _ (by have := a.positive h;omega)

theorem short (a : Roof K j r p) (h : 0 < r) (b : Occupied K j r p s) :
    Short K s ∧ Short K (four s) := by
  obtain ⟨u,v⟩ := (floor a h b).matched
  have d := (low a h b).trans (All.double a.good).below
  have l : s.1 < (four s).1 :=
    (List.lt_iff_lex_lt _ _).mpr (by simpa only [List.append_nil,four] using
      (List.Lex.append_left (fun a b : ℕ => a < b) (t₁:=[]) (t₂:=[4]) .nil s.1))
  exact ⟨⟨.matched u,((lt u.rank v.rank).mp l).trans d⟩,⟨.matched v,d⟩⟩

end
end R5Series.Figure.Gate.Fall
