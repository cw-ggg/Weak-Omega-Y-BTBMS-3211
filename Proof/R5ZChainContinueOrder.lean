import R5ZChainNested

/-! 对任意原生表，固定截点以下的可达集由局部权完全排序。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open Ordinal
variable {T V W : Table} {x d e i j : ℕ} {h : Addr}

abbrev Reach (d : ℕ) := Relation.ReflTransGen (Edge d)

theorem truncate (l : d ≤ x) (w : x ≤ T.n) : Reach d (T.take x) T := by
  induction T using (R5Series.wf d).induction with
  | h T ih =>
    rcases w.eq_or_lt with r|r
    · rw [take_long r.ge]
    have p : Edge d (T.take (T.n-1)) T := .take (by omega) (by omega)
    have q := ih _ p (by rw [take_n];omega)
    rw [take_take _ (by omega : x ≤ T.n-1)] at q
    exact q.tail p

theorem earlier {a : ℕ} (q : T.Peak x h a) (l : d ≤ a) (b : i ≤ j) : Reach d (term q i) (term q j) := by
  induction j,b using Nat.le_induction with
  | base => exact .refl
  | succ j _ ih =>
    have r := truncate (T:=term q (j+1)) ((l.trans q.left.le).trans (border_ge x a j))
      (by rw [term_n];exact border_mono _ _ (Nat.le_succ _))
    rw [term_head] at r
    exact ih.trans r

theorem siblings (u : Edge d V T) (v : Edge d W T) : Reach d V W ∨ Reach d W V := by
  cases u with
  | take w l =>
    cases v with
    | take y _ => rw [Nat.succ.inj (w.symm.trans y)];exact .inl .refl
    | copy y p m t b =>
      obtain rfl := Nat.succ.inj (w.symm.trans y)
      rw [term_eq p t b,← term_zero p];exact .inl (earlier p m (Nat.zero_le _))
  | copy w p l t b =>
    rw [term_eq p t b]
    cases v with
    | take y _ =>
      obtain rfl := Nat.succ.inj (w.symm.trans y)
      rw [← term_zero p];exact .inr (earlier p l (Nat.zero_le _))
    | @copy _ _ _ _ _ n y q _ t' b' =>
      obtain rfl := Nat.succ.inj (w.symm.trans y)
      obtain ⟨rfl,rfl⟩ := p.unique q
      rw [term_eq p t' b']
      exact (le_total _ n).imp (earlier p l) (earlier p l)

theorem linear (u : Reach d V T) (v : Reach d W T) : Reach d V W ∨ Reach d W V := by
  induction T using (R5Series.wf d).induction with
  | h T ih =>
    rcases u.cases_tail with rfl|⟨A,k,m⟩
    · exact .inr v
    rcases v.cases_tail with rfl|⟨B,l,n⟩
    · exact .inl u
    rcases siblings m n with a|a
    · exact ih B n (k.trans a) l
    exact ih A m k (l.trans a)

theorem monotone (u : Reach d V T) (l : e ≤ d) : wt e V ≤ wt e T := by
  induction u with
  | refl => exact le_rfl
  | tail _ h ih =>
    refine ih.trans (lt_wt ?_).le
    cases h with
    | take w m => exact .take w (l.trans m)
    | copy w q m t b => exact .copy w q (l.trans m) t b

theorem reflects (u : Reach d V T) (v : Reach d W T) (l : e ≤ d) :
    wt e V ≤ wt e W ↔ Reach d V W := by
  refine ⟨fun p => ?_,fun k => monotone k l⟩
  rcases linear u v with y|y
  · exact y
  rcases y.cases_head with rfl|⟨A,k,m⟩
  · exact .refl
  refine (p.not_gt ((lt_wt ?_).trans_le (monotone m l))).elim
  cases k with
  | take w r => exact .take w (l.trans r)
  | copy w q r t b => exact .copy w q (l.trans r) t b

theorem unique (u : Reach d V T) (v : Reach d W T) (p : wt d V = wt d W) : V = W := by
  rcases ((reflects u v le_rfl).mp p.le).cases_head with rfl|⟨A,k,m⟩
  · rfl
  exact (p.ge.not_gt ((lt_wt k).trans_le (monotone m le_rfl))).elim

theorem indexed {α : Ordinal.{0}} (h : α ≤ wt d T) : ∃! V, Reach d V T ∧ wt d V = α := by
  obtain ⟨V,u,p⟩ := R5ZChain.HZY.Segment.descend h
  exact ⟨V,⟨u,p⟩,fun _ q => unique q.1 u (q.2.trans p.symm)⟩
end R5ZChainContinue
