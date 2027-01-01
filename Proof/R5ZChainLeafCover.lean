import R5ZChainLeafTree
import R5ZChainLeafPay

/-! 用真实普通末列序列覆盖整个局部叶串树。价格随实际局部秩变动。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZChain.HZY.Payment
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open TBMS.Native (Expr Column)
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open Ordinal
open Segment
noncomputable section
variable {T V : Table} {a x g i n : ℕ} {s : List ℕ} {b : Expr} {z t y : Cut}

inductive Cover (g : ℕ) : Table → List ℕ → Expr → Prop
  | nil {T : Table} {b : Expr} : Cover g T [] b
  | cons {T : Table} {a : ℕ} {s : List ℕ} {b : Expr} {c : TBMS.Native.Column} {y : Cut}
      (tail : Cover g (T.take a) s b) (space : g+1 < b.columns.length)
      (label : R y = Order.succ (mass T a))
      (ready : (chunk b.columns.length g y).entries <+: c.entries) : Cover g T (a::s) (b.snoc c)

theorem place (p : T.Peak x G a) (c : Segment.Closed T a) (l : 0 < a)
    (t : Cover g (T.take a) s b) (h : g+1 < b.columns.length)
    (e : R y = Order.succ (mass (T.take x) a)) {cs : List TBMS.Native.Column} (k : cs.length = n+1)
    (r : ∀ j, j < n+1 → ∃ u, cs[j]? = some u ∧ (chunk (b.columns.length+j) g y).entries <+: u.entries) :
    Cover g (term p n) (stack a x s n) (Expr.ofColumns (b.columns ++ cs)) := by
  have ax := p.left
  induction n generalizing cs with
  | zero =>
    obtain ⟨u,m,v⟩ := r 0 (by decide)
    have f : cs = [u] := by
      obtain ⟨w,i⟩ := List.getElem?_eq_some_iff.mp m
      simpa [i] using ((List.take_of_length_le k.le).symm.trans (List.take_succ_eq_append_getElem w))
    have eq : Expr.ofColumns (b.columns ++ cs) = b.snoc u := by
      apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj;rw [TBMSY.Band.list_columns,Expr.columns,f]
    rw [eq,stack_zero,term_zero];exact .cons (by rw [take_take _ ax.le];exact t) h e v
  | succ n ih =>
    obtain ⟨u,m,v⟩ := r (n+1) (by omega)
    obtain ⟨w,i⟩ := List.getElem?_eq_some_iff.mp m
    have f : cs = cs.take (n+1) ++ [u] := by
      rw [← i,← List.take_succ_eq_append_getElem w,List.take_of_length_le k.le]
    let d := Expr.ofColumns (b.columns ++ cs.take (n+1))
    have eq : Expr.ofColumns (b.columns ++ cs) = d.snoc u := by
      apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj;unfold d
      rw [TBMSY.Band.list_columns,Expr.columns,TBMSY.Band.list_columns,List.append_assoc,← f]
    have j : d.columns.length = b.columns.length+(n+1) := by simp [d,TBMSY.Band.list_columns,k]
    rw [eq,stack_succ]
    refine .cons (y:=y) ?_ (by omega) (by rw [same_mass p c l];exact e) (by rw [j];exact v)
    rw [top_take];apply ih (by simp [k]);intro i q
    rw [List.getElem?_take_of_lt q];exact r _ (by omega)

theorem expose {d : Expr} (m : Cover g T (a::s) d) :
    ∃ b y, Cover g (T.take a) s b ∧ g+1 < b.columns.length ∧ R y = Order.succ (mass T a) ∧
      ∃ u : TBMS.Native.Column, d = b.snoc u ∧ (chunk b.columns.length g y).entries <+: u.entries := by
  cases m with
  | cons k h l f => exact ⟨_,_,k,h,l,_,rfl,f⟩

theorem simulate {W : Segment.State} (q : Segment.Valid T s) (m : Cover g T s (code z))
    (e : Segment.Step W (T,s)) : ∃ t : Cut, R t < R z ∧ Cover g W.1 W.2 (code t) := by
  cases e with
  | erase w =>
    obtain ⟨b,y,d,_,_,u,f,_⟩ := expose m
    have p : R4Prefix.Path b (code z) := by
      apply R4Prefix.columns (R5PointAnchor.gen _);rw [f,Expr.columns];exact List.prefix_append _ _
    obtain ⟨v,r,l⟩ := R5PointAnchor.of_path p
    refine ⟨v,l.lt_of_ne ?_,by rw [r];exact d⟩
    intro j;have a := congrArg R5PointAnchor.code (Height.ordinal_eq j);rw [f,r] at a
    have := congrArg (fun t => t.columns.length) a;simp [Expr.columns] at this
  | @inside _ V a s h =>
    obtain ⟨b,y,d,p,v,r⟩ := expose m
    have l : Order.succ (mass V a) < R y := by rw [v];exact Order.succ_lt_succ (lt_wt h)
    obtain ⟨j,l'⟩ := Height.obtain_rank l
    obtain ⟨t,f,k⟩ := pay (z:=z) (x:=y) r p (l'.trans_lt l) 0
    obtain ⟨u,⟨c,w,h'⟩,i,b'⟩ := restart k
    have r' := b'.eq_of_length (by omega)
    obtain rfl := TBMSY.BTBMS.NER.Raw.Scope.cols_inj r'
    refine ⟨t,f,?_⟩;rw [w];exact .cons (by rw [(Segment.fixed h).1];exact d) p l' h'
  | @outside _ x a s w p n =>
    cases q;rename_i b0 _ c _
    obtain ⟨b,y,d,o,v,r⟩ := expose m
    have l : Order.succ (mass (T.take x) a) < R y := by
      rw [v];exact Order.succ_lt_succ (wt_take p.left p.bound)
    obtain ⟨j,l'⟩ := Height.obtain_rank l
    obtain ⟨t,f,cs,u,k,h⟩ := pay (z:=z) (x:=y) r o (l'.trans_lt l) n
    refine ⟨t,f,?_⟩;rw [u];exact place p c b0 d o l' k h

theorem bound (q : Segment.Valid T s) (m : Cover g T s (code z)) : localRank T s ≤ R z := by
  induction z using R5WEqualityWindow.orderF.wf.induction generalizing T s with
  | h z ih =>
    apply rank_bound;intro V r e
    obtain ⟨t,l,d⟩ := simulate q m e
    exact (ih t ((R5TriProbe.compare _ _).mp l) (Segment.move q e).1 d).trans_lt l
end
end R5ZChain.HZY.Payment
