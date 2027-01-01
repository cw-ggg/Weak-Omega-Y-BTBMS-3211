import R5ZYZone
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYFirst
open R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

/-- 首差处截短的失败预测仍然是强词。 -/
theorem earlier (k : Strong s) (l : 1 ≤ r) (y : (code s).Over r d i) :
    ∃ u : Expr, Strong u ∧ len u = i+d+1 ∧ (code s).Slide (code u) r d (i+1) ∧
      Same (code u) (code s) (i+d) ∧ (code u).Short (i+d) (code s) (i+d) (i+d) := by
  have a := y.start
  have z := y.width
  have b := y.bound_end
  obtain ⟨B,n⟩ := move_last y.prior a
  obtain ⟨u,rfl⟩ := (n.ordered (code_order _) (code_order _)).represent
  have w := (code_n u).symm.trans n.width
  have m : Upper (code u) := by
    intro j h e;rw [code_n,w] at e
    rcases (Nat.le_of_lt_succ e).eq_or_lt with rfl|e
    · exact R5Z.Thin.advance_high n.slide a (k.upper (by omega) (by omega))
    obtain ⟨g,x,p,t,v⟩ := k.upper h (e.trans b)
    exact ⟨_,_,(n.pre e).mpr p,t,v⟩
  have c : Cross (code u) 1 1 := by
    intro g x j h v p
    have e := bound p;rw [code_n,w] at e
    rcases (Nat.le_of_lt_succ e).eq_or_lt with rfl|e
    · exact k.cross h (by omega) ((n.slide.late (Nat.lt_succ_self _) a.le (h.trans_le l)).mp p)
    exact k.cross h v ((n.pre e).mp p)
  have v := (n.pre (by omega : 1 < i+d)).mpr ((k.pre (by decide : 1 < 2)).mpr (base_peak 0).bit)
  obtain ⟨q,e⟩ := high_last w (by omega) v c m
  have f : Strong u := by
    rw [code_n] at b
    have p : (Dynamics.take u (i+d)) = Dynamics.take s (i+d) := code_injective (by
      rw [code_take,code_take];exact n.pre.cuts (by rw [code_n];omega) (by rw [code_n];omega))
    have h := k.take (by omega : 2 < i+d) b.le
    rw [←p] at h
    have g := snoc_strong h (by omega : 3 ≤ q+3)
    exact (show snoc (Dynamics.take u (i+d)) (by have := h.wide;omega) (q+3) = u from
      Subtype.ext e.symm) ▸ g
  obtain ⟨_,t,p,j⟩ := y.failed
  exact ⟨_,f,w,n.slide,n.pre,(slide_same t n.slide a.le ((p.trans n.pre.symm).restrict (by omega))).short j⟩

/-- 若较小的候选在当前列仍打平，可再延长一位作覆盖。 -/
theorem miss (m : Minimum t s) (k : Strong u) (j : 1 < x) (b : x < len s)
    (w : len u = x+1) (p : Same (code u) (code s) x)
    (lt : (code u).Short x (code s) x x)
    (v₀ : (code u).Slide (code v) 1 1 (x+1)) (n : len v = x+1+1)
    (e : Same (code v) (code t) (x+1)) :
    (code v).Short (x+1) (code t) (x+1) (x+1) := by
  have f := m.1.1
  have low : u.val < s.val := short_lex (by omega) b p lt
  have a : ¬t.val ≤ v.val := fun y => low.not_ge
    (m.2 u ⟨by omega,v,⟨.inr k,by rw [w];exact v₀,by omega,e.restrict (by omega)⟩,y⟩)
  rcases e.tri with z|z|z
  · exact z
  · have pre := word_prefix (s:=v) (t:=t) (by rw [n];exact e.column z) (by omega)
    have fit : len u+1 < len t := by
      by_contra! h
      exact a (pre.eq_of_length (by change len v = len t;omega)).ge
    rw [←w] at v₀
    obtain ⟨i,hi,q,g,y⟩ := slide_large (v₀.target (e.column z)
      (by intro i h;unfold push;split <;> omega)) (by omega) (num t.val (len u+1)+1)
    let r' := snoc u (by omega) i
    have rw' : len r' = len u+1 := by change (u.val ++ [i+1]).length = _;rw [List.length_append];rfl
    have qw := (code_n _).symm.trans g.width
    have h : Covers t r' := by
      refine ⟨by omega,q,⟨.inr (snoc_strong k hi),by rw [rw'];exact g.slide,by omega,g.pre.restrict (by omega)⟩,?_⟩
      exact le_of_lt (show t.val < q.val from short_lex fit (by omega) g.pre.symm (num_cmp g.pre.symm fit (by omega) y))
    have eq : Same (code r') (code u) (x+1) := by rw [←w];exact snoc_pre _ _
    exact ((m.2 _ h).not_gt (show r'.val < s.val from short_lex (by omega : x < len r') b
      ((eq.restrict (Nat.le_succ _)).trans p) (eq.symm.short lt))).elim
  exact (a (le_of_lt (show t.val < v.val from short_lex (by omega) (by omega) e.symm z))).elim

/-- 把失败预测再作直接像，末位可不精确。 -/
theorem transport (m : Minimum t s) (k : Strong s) (l : 1 ≤ r) (y : (code s).Over r d i) :
    ∃ X : Table, Span (code s) X (push 1 1 ∘ push r d) (i+1) ∧
      Same X (code t) (i+d+1) ∧ X.Short (i+d+1) (code t) (i+d+1) (i+d+1) := by
  obtain ⟨u,h,w,p,e,z⟩ := earlier k l y
  obtain ⟨_,v,f,b⟩ := m.1
  have a := y.start
  have g := y.bound_end;rw [code_n] at g
  have s₀ := (f.slide.restrict g.le).source e
  obtain ⟨Y,q⟩ := move_last s₀ (by omega)
  obtain ⟨t',rfl⟩ := (q.ordered (code_order _) (code_order _)).represent
  have pre := q.pre.trans ((m.pre f b).restrict g)
  exact ⟨_,p.join q.slide (by intro j h;unfold push;split <;> omega),pre,
    miss m h (by omega) g w e z q.slide ((code_n _).symm.trans q.width) pre⟩

end R5ZYFirst
