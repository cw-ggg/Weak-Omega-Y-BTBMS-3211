import R5ZChainArmsGround

/-! 每个宽度的原始 C 真支都可使用。无高行的全部弱表得到实际严格界。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY
open R5PointAnchor (code child)
open R5TriProbe (R)
open TBMS.Native (ExprLt)
open WeakE.Cover.Search
open WeakE (Segment)
variable {X : Segment} {T : Table} {F : Table → Rates → Prop} {p : Rates} {n i j : ℕ}

theorem prefix_segment (n : ℕ) : ∃ X : Segment, X.val = Cap.prefixB n := by
  have f : ExprLt (code C) WeakE.E := by rw [Cap.cap];unfold ExprLt;decide +kernel
  have y := R5PointAnchor.smaller Cap.active.ne n
  rw [R5TriProbe.compare,← R4Validity.lt_iff] at y
  exact ⟨⟨Cap.prefixB n,R5PointAnchor.gen _,.inl (_root_.trans y f)⟩,rfl⟩

theorem prefix_route (e : X.val = Cap.prefixB n) (l : i < j) (d : j ≤ n) : Route X (high i) j i := by
  induction j,l using Nat.le_induction with
  | base => exact .single (cap_head e d)
  | succ j l ih => exact (weaken (.single (cap_head e d)) (high_mono (by omega))).trans (ih (by omega))

def Fit (T : Table) (p : Rates) :=
  ∀ ⦃h i j⦄, 4 ≤ i → RecordEdge T h i j → p h i j ≤ high (i-2)

theorem Book.prefix (b : Book F) (h : F T p) (v : Fit T p) (w : 4 ≤ T.n) :
    wt 4 T ≤ R (child C (T.n-3)) := by
  obtain ⟨X,e⟩ := prefix_segment (T.n-3)
  apply b.price h _ (by change R4Lower.Earlier X.val;rw [e];exact Cap.donors _) e
  · rw [Zero.Aligned,Zero.Frame,show code (child C (T.n-3)) = Cap.prefixB _ from rfl,Cap.size]
    refine ⟨⟨w,by omega,?_⟩,by omega⟩
    have g : 1 ≤ T.n-3 := by omega
    generalize T.n-3 = k at g ⊢
    induction k,g using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ k _ ih => rw [Cap.grow k,TBMS.Native.Expr.columns];exact ih.trans (List.prefix_append _ _)
  rintro _ _ _ ⟨u,i,j,m,y,rfl,rfl,a⟩
  have := Table.lt y.bit;have := Table.bound y.bit
  exact weaken (prefix_route e (by omega) (by omega)) (a.trans (v m y))

theorem ground_price (o : Ground T) (w : 4 ≤ T.n) :
    wt 4 T ≤ R (child C (T.n-3)) ∧ wt 4 T < R C := by
  suffices e : wt 4 T ≤ R (child C (T.n-3)) from ⟨e,e.trans_lt (R5PointAnchor.smaller Cap.active.ne _)⟩
  apply ground_book.prefix (p:=basic) ⟨o,rfl⟩ _ w
  intro h i j _ b
  exact (show basic h i j ≤ high (h.q-2) from
    (List.cons_lt_cons_self.mpr (List.nil_lt_cons _ _)).le).trans
      (high_mono (Nat.sub_le_sub_right (loc b.bit).root _))
end R5ZChainArms
