import R5ZChainZeroLow

/-! 零支仅留下第二次高切以后的非零复制不变量。对应的列删除由普通前缀定理自动给出。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZChain.HZY.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open TBMS.Native (Expr Column)
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open Ordinal
open Segment Payment
noncomputable section
variable {T V : Table} {a x g j i n : ℕ} {s : List ℕ} {b : Expr} {z t y : Cut}

open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
local notation "B" => R5Series.board
variable {u v : State} {w : GeneratedExpr}

local notation "ch" => OmegaY.PTO.child

open TBMSY.BTBMS.NER

def Aligned (T : Table) (b : Expr) := Frame 1 T b ∧ b.columns.length+2 = T.n

/-- 显示对应须保真前缀。每个内部正复制须给出新增普通列和一段原生下降。 -/
structure Arms (P : Table → Expr → Prop) : Prop where
  trim : ∀ {T b x}, Aligned T b → P T b → T.n = x+1 → 4 ≤ x →
    Paid (T.take x) ∨ P (T.take x) (Expr.ofColumns (b.columns.take (x-2)))
  copy : ∀ {T b x g a}, Aligned T b → P T b → T.n = x+1 →
    ∀ (q : T.Peak x g a), 4 ≤ a → ∀ n, Paid (term q (n+1)) ∨ ∃ cs : List TBMS.Native.Column,
      cs.length = (n+1)*(x-a) ∧
      Relation.TransGen Raw.Step (Expr.ofColumns (b.columns.take (x-2) ++ cs)) b ∧
      P (term q (n+1)) (Expr.ofColumns (b.columns.take (x-2) ++ cs))

theorem shorter (l : Aligned T b) (w : T.n = x+1) (k : 4 ≤ x) :
    Aligned (T.take x) (Expr.ofColumns (b.columns.take (x-2))) := by
  obtain ⟨⟨_,_,p⟩,e⟩ := l
  have v := p.take (x-2)
  rw [List.take_of_length_le (by rw [Cap.size];omega : (Cap.prefixB 1).columns.length ≤ x-2)] at v
  simp only [Aligned,Frame,take_n,TBMSY.Band.list_columns,List.length_take]
  exact ⟨⟨by omega,by omega,v⟩,by omega⟩

theorem Arms.price {P : Table → Expr → Prop} (p : Arms P) (l : Aligned T (code z))
    (e : P T (code z)) : wt 4 T ≤ R z := by
  induction T using (R5Series.wf 4).induction generalizing z with
  | h T ih =>
    have pop {x} (w : T.n = x+1) (k : 4 ≤ x) : wt 4 (T.take x) < R z := by
      let b := Expr.ofColumns ((code z).columns.take (x-2))
      have a : R4Prefix.Path b (code z) := by
        apply R4Prefix.columns (R5PointAnchor.gen _);unfold b;rw [TBMSY.Band.list_columns];exact List.take_prefix _ _
      obtain ⟨u,y,q⟩ := R5PointAnchor.of_path a
      have m := shorter l w k
      have r := p.trim l e w k
      unfold b at y;rw [← y] at m r
      rcases r with r|r
      · exact (r.close m.1).trans_le q
      refine (ih _ (.take w k) m r).trans_lt (q.lt_of_ne ?_)
      intro h
      have g := m.2;rw [Height.ordinal_eq h,take_n] at g;have := l.2;omega
    apply wt_le;intro V d
    cases d with
    | take w k => exact pop w k
    | @copy _ _ x g a n w q r f h =>
      rw [term_eq q f h]
      have k := r.trans q.left.le
      cases n with
      | zero => rw [term_zero];exact pop w k
      | succ n =>
        rcases p.copy l e w q r n with paid|⟨cs,u,v,y⟩
        · obtain ⟨v,e',m,h,f⟩ := paid
          rw [e'];exact ((low m h f).trans order.1).trans_le (lower (x:=child C 1) l.1.2.2)
        obtain ⟨t,o,b⟩ := Height.written (z:=z) rfl v
        have z' := l.2
        have d' := (shorter l w k).1.2.2;rw [TBMSY.Band.list_columns] at d'
        have m : Aligned (term q (n+1)) (code t) := by
          simp only [Aligned,Frame,o,term_n,border,TBMSY.Band.list_columns,List.length_append,List.length_take,u]
          exact ⟨⟨by omega,by omega,d'.trans (List.prefix_append _ _)⟩,by omega⟩
        rw [← o] at y
        exact (ih _ (term_step q w r (n+1)) m y).trans_lt b
end
end R5ZChain.HZY.Zero
