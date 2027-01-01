import R5ZChainBillRows

/-! 逐个支付新列，直到露出越过当前截点的活动峰。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale (Table Addr)
open OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue
open R5TriProbe (R)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open TBMS.Native (Column Expr)
open Ordinal
noncomputable section
variable {T U : Table} {r a p j i n d f : ℕ} {g : Addr} {q : T.Peak p g a}
  {c : Column} {z x t s : Cut} {α : Ordinal.{0}}

theorem Slot.strict (h : Slot d T s c f x t) : R s < R t := by
  refine h.floor.lt_of_ne ?_
  intro e
  have z := congrArg (fun u => (code u).columns.length) (Height.ordinal_eq e)
  simp [h.word,Height.put,Expr.columns] at z

structure Stop (r d : ℕ) (T : Table) (s : Cut) (c : Column) (f : ℕ) (x t : Cut) : Prop where
  slot : Slot d T s c f x t
  grove : Grove r T
  over : R t < wt 4 T
  ends : (T.n = d ∧ r+1 = d) ∨
    ∃ p, T.n = p+1 ∧ d ≤ p ∧ ∃ q : T.Peak p (bare r 1) r, ∃ n, wt 4 (term q (n+1)) > R t

theorem stop (b : Slot d T s c f x t) (m : 4 ≤ r) (l : r < d) (v : d ≤ T.n) (o : Grove r T)
    (anchor : r+1 < d → d < T.n → T.Peak d (bare r 1) r)
    (paid : r+1 < d → wt 4 (T.take d) ≤ R s) (bad : R t < wt 4 T) :
    ∃ U y u, Stop r d U s c f y u ∧ Reach d U T ∧ R u ≤ R t := by
  induction T using (R5Series.wf d).induction generalizing x t with
  | h T ih =>
    rcases v.eq_or_lt with w|w
    · rcases (Nat.succ_le_of_lt l).eq_or_lt with e|e
      · exact ⟨_,_,_,⟨b,o,bad,.inl ⟨w.symm,e⟩⟩,.refl,le_rfl⟩
      have k := paid e;rw [take_long w.ge] at k
      exact (bad.not_ge (k.trans b.floor)).elim
    have go {U} (e : Edge d U T) (g : Grove r U) (k : R t < wt 4 U) :
        ∃ V y u, Stop r d V s c f y u ∧ Reach d V T ∧ R u ≤ R t := by
      obtain ⟨_,_,_,b',h,_⟩ := b.reply e
      have x' := stable (.single e)
      have y : r+1 < d → d < U.n → U.Peak d (bare r 1) r := by
        intro y z
        have t' := anchor y w
        cases e with
        | take => rw [take_n] at z;exact t'.transport ((take_same _ _).symm (lt_min_iff.mp z).1)
        | copy _ p l u v => rw [term_eq p u v];exact t'.transport (term_pre _ _ (l.trans_lt p.left)).symm
      obtain ⟨_,_,_,i,j,a⟩ := ih _ e b' (wide (.single e) v) g y (by rw [x'];exact paid) (h.trans k)
      exact ⟨_,_,_,i,j.tail e,a.trans h.le⟩
    rcases o.split ((Nat.succ_le_of_lt l).trans_lt w) with ⟨p,h,q,g⟩|⟨p,h,a,q,k,h',y⟩
    · rw [wt_limit q h m,Ordinal.lt_iSup_iff] at bad
      obtain ⟨n,t'⟩ := bad
      cases n with
      | zero => rw [term_zero] at t';exact go (.take h (by omega)) g t'
      | succ n => exact ⟨_,_,_,⟨b,o,by rw [wt_limit q h m];exact t'.trans_le (Ordinal.le_iSup _ _),
          .inr ⟨_,h,by omega,q,n,t'⟩⟩,.refl,le_rfl⟩
    have u : d ≤ a := by
      rcases (Nat.succ_le_of_lt l).eq_or_lt with e|e
      · exact e.ge.trans h'
      exact internal o (by omega) (anchor e w) k q h'
    rw [wt_limit q k (by omega : 4 ≤ a),Ordinal.lt_iSup_iff] at bad
    obtain ⟨n,t'⟩ := bad
    exact go (term_step q k u n) (y n) t'
end
end R5ZChainBill
