import R5ZChainArmsPlan

/-! 将纯图规则送入上游 Arms。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open TBMS.Native TBMSY.BTBMS.NER WeakE.Cover WeakE.Cover.Search
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY.Zero (Aligned Arms Paid)
open WeakE (Segment)
variable {X Y : Segment} {i j x c p y n k : ℕ} {w v β δ : List Letter}
  {r s : Graph} {T : Table} {b : Expr}

theorem trim_models (l : X.val.columns.length = x+1) (sh : Shape X) (h : Models X r)
    (q : Below s (Trim r x)) : ∃ Y : Segment, Y.val = Expr.ofColumns (X.val.columns.take x) ∧
      Shape Y ∧ Models Y s := by
  obtain ⟨Y,_,m,u,t⟩ := delete sh (by omega)
  have k : Y.val.columns.length = x := by omega
  refine ⟨Y,?_,m,?_⟩
  · apply Raw.Scope.cols_inj;rw [TBMSY.Band.list_columns]
    apply List.ext_getElem?;intro i;rw [List.getElem?_take];split
    · exact t i (by omega)
    exact List.getElem?_eq_none (by omega)
  intro w i j e
  obtain ⟨d,a⟩ := q e
  exact past (h a) (fun _ o => t _ (by omega))

theorem arms : Arms Feasible := by
  constructor
  · rintro T _ x l ⟨np,X,rfl,sh,r,h,p⟩ w d
    obtain ⟨s,q,u⟩ := ((unfold_schedule p).resolve_left np).1 w d
    have := l.2
    obtain ⟨Y,e,m,v⟩ := trim_models (by omega) sh h q
    rw [← e];exact enter u m v
  rintro T _ x g a l ⟨np,X,rfl,sh,r,h,p⟩ w q d n
  obtain ⟨β,δ,s,k,y,u,s'⟩ := ((unfold_schedule p).resolve_left np).2 w q d n
  have := l.2;have := q.left
  obtain ⟨Y,e⟩ := respond k sh (by omega) (h y) (Nat.succ_pos n)
  obtain ⟨cs,hc,hv⟩ := suffix_cols e
  rcases enter s' e.shape (fun ⦃_ _ _⦄ v => models_next h e (u v)) with q'|f
  · exact .inl q'
  right;rw [show x-2-(a-2) = x-a by omega] at hc
  exact ⟨cs,hc,by rw [← hv];exact e.path,by rw [← hv];exact f⟩
end R5ZChainArms
