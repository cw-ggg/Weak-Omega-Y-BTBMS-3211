import R5SeriesFigureRun

/-! 第二父号为零、第一父号指向前一列时，两侧同下标的子项等秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace R5Series.Figure
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5PointAnchor (code child)
noncomputable section

theorem Good.boundary {K j : ℕ} {p : Data} (g : Good K p) (w : width p = j+1) (l : 3 ≤ j)
    (e : (cols p)[j]? = some (Grid.dbl (j-1) 0)) (n : ℕ) :
    R5Translator.EqualRank (next p n).1 (next p n).2 := by
  obtain ⟨y,x,rfl,t⟩ := g
  change (code x).columns.length = j+1 at w
  change (code x).columns[j]? = _ at e
  obtain ⟨r,m,s,_,_,b⟩ := t.atCol (j:=j) (by omega) (by omega)
  obtain ⟨rfl,rfl⟩ : r = j-1 ∧ m = 0 := by
    simpa [Grid.dbl,R5PointAnchor.bare] using b.symm.trans e
  have eq : (code x).columns = (code x).columns.take j ++ [Grid.dbl (j-1) 0] := by
    have k := List.take_succ_eq_append_getElem (l:=(code x).columns) (i:=j) (by omega)
    rw [List.getElem?_eq_getElem (by omega)] at e
    rw [← w,List.take_length,Option.some.inj e] at k
    exact k
  obtain ⟨P,u,f⟩ := (t.take l).trace
  have site := f (i:=j-1) (.inr (by omega)) (by rw [List.length_take];omega)
  have localEq (i : ℕ) : EqualFixed (term s.basic.mark i) (child x i) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      exact Grid.solve _ (Grid.ending s.basic (by omega) t.cross u site eq i ih) rfl
  have h : (board y).n = j+2+1 := by rw [t.len,w]
  rw [raw_next]
  refine ⟨OmegaY.PTO.child y n,child x n,rfl,rfl,?_⟩
  let A := term s.basic.mark n
  have beginY : A.take 5 = beginAt (K+2) := by
    unfold A
    rw [term_cut _ _ (by omega),t.beginY]
  have a : A.take 2 = base (K+2) := by
    rw [← take_take _ (by decide : 2 ≤ 5),beginY,begin2 (by omega : 1 ≤ K+2)]
  have size : 4 < A.n := by
    have z := border_ge (j+2) 2 n
    unfold A
    rw [term_n];omega
  have v : EqualFixed A (child x n) := localEq n
  have c := wt_take (A:=A) (d:=2) (m:=4) (by decide) size
  rw [← take_take _ (by decide : 4 ≤ 5),beginY,begin4 (by omega : 1 ≤ K+2),
    R5Series.lifted (by omega : 1 ≤ K+2),v.eq] at c
  have attached : Attached A 0 2 := t.attached.next s.basic.mark le_rfl n
  rw [← core,native _ h s.basic.mark,wt_power (cross_zero _ _) (by decide : 0 < 2) attached,a,v.eq,
    show wt 0 (base (K+2)) = OmegaY.PTO.b (K+2) from core _]
  exact R5TriAnchor.attach_fixed (fixed (by omega)) v.fixed c

end
end R5Series.Figure
