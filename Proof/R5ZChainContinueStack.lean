import R5ZChainContinueOrder

/-! 空宿主只删尾的树就是以首个宿主为截点的整棵原生局部树。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY.Segment
open Ordinal
variable {A T V : Table} {a d x i j n : ℕ} {s : List ℕ} {u v : State}

inductive RowStack (A : Table) (d : ℕ) : Table → List ℕ → Prop
  | empty {T : Table} (w : T.n = d) : RowStack A d T []
  | add {T : Table} {a : ℕ} {s : List ℕ} (base : d ≤ a) (same : col T a = col A d)
      (prev : RowStack A d (T.take a) s) : RowStack A d T (a::s)

theorem RowStack.push (o : RowStack A d T (a::s)) (p : T.Peak x G a) (n : ℕ) :
    RowStack A d (term p n) (stack a x s n) := by
  cases o with
  | add l m r =>
    induction n with
    | zero =>
      rw [stack_zero];exact .add l ((by simpa only [zero_mul,add_zero] using host p 0 :
        col (term p 0) a = col T a).trans m) (by rw [term_cut p _ p.left.le];exact r)
    | succ n ih =>
      rw [stack_succ]
      exact .add (by omega) ((host p _).trans m) (by rw [top_take];exact ih)

theorem RowStack.step (o : RowStack A d T s) (e : Step v (T,s)) :
    Edge d v.1 T ∧ RowStack A d v.1 v.2 := by
  cases e with
  | erase w => cases o with | add l _ r => exact ⟨.take w l,r⟩
  | @inside _ V a s e =>
    cases o with
    | add l b r =>
      have t := fixed e
      refine ⟨?_,.add l ?_ (by rw [t.1];exact r)⟩
      · cases e with
        | take w u => exact .take w (by omega)
        | copy w p u y k => exact .copy w p (by omega) y k
      apply Eq.trans _ b
      cases e with
      | take _ f => exact (take_same _ _).colEq f
      | copy _ p z y k => rw [term_eq p y k];exact (term_pre _ _).colEq (by have := p.left;omega)
  | outside w p n =>
    refine ⟨term_step p w ?_ n,o.push p n⟩
    cases o;assumption

theorem RowStack.back (o : RowStack A d T s) (q : Valid T s) (e : Edge d V T) :
    ∃ r, Step (V,r) (T,s) := by
  cases q with
  | nil =>
    cases o;cases e with
    | take => omega
    | copy _ p => have := p.left;omega
  | @cons T a s _ f c _ =>
    cases o with
    | add l b _ =>
      cases e with
      | take w _ =>
        by_cases k : T.n = a+1
        · obtain rfl := Nat.succ.inj (w.symm.trans k);exact ⟨_,.erase k⟩
        exact ⟨_,.inside (.take w (by omega))⟩
      | @copy _ _ x h i n w p z y g =>
        have r : a < x := by
          by_contra! k
          obtain rfl : a = x := by omega
          have v : col T a h i := p.bit
          rw [b] at v;exact z.not_gt (Table.lt v)
        rw [term_eq p y g]
        rcases c.classify w r p with u|⟨rfl,rfl,_⟩
        · exact ⟨_,.inside (term_step p w u n)⟩
        exact ⟨_,.outside w p n⟩

theorem RowStack.value (o : RowStack A d T s) (q : Valid T s) : wt d T = localRank T s := by
  induction T using (R5Series.wf d).induction generalizing s with
  | h T ih =>
    apply le_antisymm
    · apply wt_le;intro V e
      obtain ⟨r,k⟩ := o.back q e
      exact (ih _ e (o.step k).2 (move q k).1).trans_lt (next_rank k)
    apply rank_bound;intro V r k
    obtain ⟨e,w⟩ := o.step k
    exact (ih _ e w (move q k).1).symm.trans_lt (lt_wt e)
end R5ZChainContinue
