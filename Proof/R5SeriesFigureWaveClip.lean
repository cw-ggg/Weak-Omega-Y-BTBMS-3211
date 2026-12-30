import R5SeriesFigureWaveBuild

/-! 普通首块中，双零父号列的后一列可截为紧邻单头。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Series.Figure.Gate.Wave
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (child code)
open R5WReselectReview (Cut)
open Grid (Trace Stamp dbl)
open Layer (Points)
open Nest (Level)
open Fall (Single Mark Over Step)
open TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
noncomputable section
variable {K j r a i u : ℕ} {y v : GeneratedExpr} {x z t : Cut} {p q s : Data}
  {A B : Table} {P : Points} {cs : List TBMS.Native.Column}

theorem link_copy (b : Link cs u) : ∃ c ds,
    (cs.drop (u+1)).map (raiseColumn (u+1) (cs.length-u)) = c :: ds ∧
    (R5PointAnchor.bare (cs.length+1)).entries <+: c.entries := by
  obtain ⟨c,e,d⟩ := b
  have l := (List.getElem?_eq_some_iff.mp e).1
  have eq : cs.drop (u+1) = c :: cs.drop (u+1+1) := by
    rw [List.drop_eq_getElem_cons l,(List.getElem?_eq_some_iff.mp e).2]
  rw [eq,List.map_cons]
  have k : TBMSY.BTBMS.NER.bump u (cs.length-u) u = cs.length := by rw [TBMSY.BTBMS.NER.bump,if_neg (lt_irrefl _)];omega
  refine ⟨_,_,rfl,?_⟩
  rcases d with rfl|⟨v,rfl⟩
  · unfold R5PointAnchor.bare;rw [raiseColumn,Socket.bump_succ,k];exact List.prefix_refl _
  rw [Grid.new_dbl,k];exact List.prefix_append _ _

theorem next_ordinary (b : Root K A (code z).columns a u) (f : Step K v z y x) :
    ∃ t : Cut, (code t).columns = (code x).columns ++ [R5PointAnchor.bare ((code z).columns.length+1)] := by
  obtain ⟨_,t,_,_,h⟩ := b.above
  have l : 0 < u := by
    obtain ⟨_,e,_⟩ := f.base.fixed.ready.2
    by_contra! g;have a := b.col;rw [e,show u=0 by omega,List.getElem?_cons_zero] at a;cases a
  have rep := Grid.bare_repetition h b.col l l
  obtain ⟨c,ds,e,n⟩ := link_copy b.link
  have q : ((code x).snoc c).columns <+: (code (child t 1)).columns := by
    rw [rep.2,rep.1,Grid.splice,e,f.col,TBMS.Native.Expr.columns,TBMS.Native.Expr.columns]
    exact ⟨ds,by rw [List.append_assoc];rfl⟩
  have m := R4Prefix.columns (R5PointAnchor.gen _) q
  have d := R4Prefix.heads (R4Prefix.generated (R5PointAnchor.gen _) m)
    (by simp [R5PointAnchor.bare] : R5PointAnchor.bare ((code z).columns.length+1) ≠ .nil) n
  obtain ⟨u0,y0,_⟩ := R5PointAnchor.of_path (d.trans m)
  exact ⟨_,by rw [y0,TBMS.Native.Expr.columns]⟩

structure Pair (K : ℕ) (v : GeneratedExpr) (z : Cut) (y : GeneratedExpr) (x : Cut) : Prop extends Step K v z y x where
  trace : ∃ P, Trace (board v) (code z).columns P ∧ P 2 0
  adjacent : Single K (board y) (code x).columns (board v).n (code z).columns.length

theorem make (b : Mark K j r p (raw v z)) : ∃ y x, Pair K v z y x := by
  obtain ⟨_,_,e,k⟩ := b.limit
  obtain ⟨rfl,rfl⟩ := Nest.raw_inj e
  obtain ⟨i,u,o⟩ := root b
  obtain ⟨y,x,f⟩ := k.step
  obtain ⟨A,g,h⟩ := next_weak o f
  obtain ⟨t,d⟩ := next_ordinary o f
  exact ⟨_,_,f,k.trace,_,_,g,h,d⟩

end
end R5Series.Figure.Gate.Wave
