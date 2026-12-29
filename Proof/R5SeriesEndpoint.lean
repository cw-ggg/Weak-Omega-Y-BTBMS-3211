import R5SeriesEnding

/-! 公开双层点的消去。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Series.Layer
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (Ready code child rank_limit)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
open scoped Ordinal
noncomputable section
variable {A : Table} {e r v : ℕ} {P : Points} {cs : List TBMS.Native.Column} {y : Cut}

def Sound (A : Table) := ∀ {P : Points} {cs : List TBMS.Native.Column} {y : Cut},
  Trace A cs P → (code y).columns = cs → EqualFixed A y

def Smaller (A : Table) := ∀ {B}, wt 2 B < wt 2 A → Sound B

theorem agree (t : Trace A cs P) (p : (code y).columns = cs) : Ready (code y).columns :=
  Trace.ready (P:=P) (A:=A) (by rw [p];exact t)

theorem pair_solve (w : A.n = e+1) (c : Cross A 2 1) (t : Trace (A.take e) cs P)
    (q : EndPoint A e r) (s : P r v) (eq : (code y).columns = cs ++ [paircol v])
    (h : Smaller A) : EqualFixed A y := by
  have a := agree (.mark w c t q s) eq
  have o : code y = (TBMS.Native.Expr.ofColumns cs).snoc (paircol v) := by
    apply Scope.cols_inj;rw [eq,TBMS.Native.Expr.columns,TBMSY.Band.list_columns]
  have l : R5PointAnchor.Live (code y) := ⟨_,_,_,_,o⟩
  rcases q.lower.eq_or_lt with m|z
  · subst r
    obtain ⟨_,rfl⟩ := ((t.info s).2.2).resolve_right (by omega)
    have f := R4Prefix.columns (R5PointAnchor.gen y) (y:=TBMS.Native.Expr.ofColumns cs)
      (by rw [eq,TBMSY.Band.list_columns];exact List.prefix_append _ _)
    obtain ⟨x,p,_⟩ := R5PointAnchor.of_path f
    have u := h (wt_take q.mark.left.le q.mark.bound) (y:=x) t (by rw [p,TBMSY.Band.list_columns])
    rw [← p] at o
    have d : Gate A e := by
      refine ⟨q.mark.bound,c,(Trace.mark w c t q s).chain,q.mark,?_,?_⟩
      · intro g i a
        constructor
        · intro f;exact ⟨(q.bound a f).1,(q.bound a f).2.antisymm a⟩
        rintro ⟨rfl,rfl⟩;exact q.site
      intro g i j l b m n;omega
    have fix := u.fixed
    rw [← u.eq] at fix
    have r := R5PointAnchor.double_rank o u.ready u.fixed
    exact ⟨by rw [d.finish w fix,u.eq,r],by rw [r];exact OneY.PairPTO.epsilonAbove_fixed _,a⟩
  have m (n : ℕ) : EqualFixed (term q.mark n) (child y n) := by
    induction n using Nat.strong_induction_on with
    | h n ih => exact h (lt_wt (term_step q.mark w le_rfl n)) (ending q z c t s eq n ih) rfl
  refine ⟨?_,?_,a⟩
  · rw [wt_limit q.mark w le_rfl,rank_limit l]
    exact congrArg iSup (funext fun n => (m n).eq)
  rw [rank_limit l];exact fixed_sup (fun n => (m n).fixed)

end
end R5Series.Layer
