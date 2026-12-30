import R5SeriesFigureAnchorStack
import R5ExpWord

/-! 任意零父号上界都是同根双头。所有孩子的局部秩相等。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series.Figure.Gate.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child Ready)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Nest (Level Vertical)
open Nest.Power (Bar)
open Ordinal
open scoped Ordinal
noncomputable section
variable {K j n : ℕ} {y u v : GeneratedExpr} {x t z : Cut} {p q : Data}

theorem shape (g : Good K (raw y x)) : Shape K (board y) (code x).columns := by
  obtain ⟨_,_,f,c⟩ := g
  obtain ⟨rfl,rfl⟩ := Nest.raw_inj f;exact c

theorem eq_level (s : Shape K (board y) (code x).columns) : Level K (board y) x := by
  obtain ⟨_,t,_⟩ := s.trace;exact ⟨s.beginY,t.chain,s.attached,Grid.solve _ t rfl⟩

theorem base (a : Roof K j 0 (raw y x)) : code x = (code (child x 0)).snoc R5PointAnchor.duo ∧
    (code (child x 0)).columns.length = j ∧ Level K ((board y).take (j+2)) (child x 0) := by
  have w := a.wide
  have c : (code x).columns.length = j+1 := a.len
  have d : (code x).columns[j]? = some (Grid.dbl 0 0) := a.mark
  have v := List.take_add_one (l:=(code x).columns) (i:=j)
  rw [List.take_of_length_le c.le,d] at v
  obtain ⟨u,z,e,t⟩ := a.good.pre w
  have b : (code z).columns = (code x).columns.take j :=
    (congrArg cols e.symm).trans (cols_cut _ _)
  have l : code x = (code z).snoc R5PointAnchor.duo := by
    apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj;rw [TBMS.Native.Expr.columns,b];exact v
  have h := eq_level t
  rw [R5PointAnchor.double_zero l h.fixed.ready]
  refine ⟨l,by rw [b,List.length_take,c];omega,?_⟩
  have f : (board y).take (j+2) = board u := by
    rw [board,← code_take];exact congrArg OmegaY.Normalization.Scale.code (Subtype.ext (congrArg Prod.fst e))
  rw [f];exact h

theorem bar (a : Roof K j 0 (raw y x)) : Bar K j y x := by
  have s := shape a.good
  have c : (code x).columns.length = j+1 := a.len
  have d : (code x).columns[j]? = some (Grid.dbl 0 0) := a.mark
  have w := a.wide
  obtain ⟨_,_,u,_,_,b⟩ := s.atCol (j:=j) (by omega) (by omega)
  rw [d] at b;cases b
  have m : Grid.Stamp (board y) (j+2) 2 2 := u
  have down : ∀ {g i}, 2 ≤ i → (m.peak.down g i (j+2) ↔ g = G ∧ i = 2) := by
    intro g i l
    refine ⟨fun v => ⟨(m.basic.bound l v).1,(m.basic.bound l v).2.antisymm l⟩,?_⟩
    rintro ⟨rfl,rfl⟩;exact m.basic.site
  obtain ⟨e,f,t⟩ := base a
  have k := eq_level s
  have r := t.fixed.ready
  refine ⟨by omega,by rw [s.len,c],k,m.peak,down,e,f,r,?_,?_⟩
  · intro n
    induction n with
    | zero => rw [term_zero,t.fixed.eq]
    | succ n ih =>
      have l : Linked (board y) 2 (j+2) := fun {_} u v => k.linked u (v.trans m.peak.bound)
      rw [wt_tower m.peak (by decide) s.cross l down,t.fixed.eq,ih,R5PointAnchor.double_step e r]
  intro n
  obtain ⟨_,_,h,u⟩ := r
  have q : Ready (code (child x n)).columns := by
    rw [R5PointAnchor.double_cols e h]
    exact t.fixed.ready.more (R5PointAnchor.clear_blocks u (R5PointAnchor.clear_bare (by decide)) _ _ _)
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [R5PointAnchor.double_cols e h,R5PointAnchor.recursion h,← R5PointAnchor.double_cols e h,
    Socket.out_cols,Socket.run,Socket.full q]

theorem obtain_bar (a : Roof K j 0 p) : ∃ y x, p = raw y x ∧ Bar K j y x := by
  obtain ⟨y,x,rfl,_⟩ := a.good;exact ⟨_,_,rfl,bar a⟩

end
end R5Series.Figure.Gate.Zero
