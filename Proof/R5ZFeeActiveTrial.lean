import R5ZFeeActiveZero
/-! 两份真实试写的名称、许可、跨界报价。全域首败时两表均无严格私片。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest.Active
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n : ℕ} {h g H : Addr} {T : Symbol}
variable {y z L X : ℕ}
open OmegaY.Expansion.Dynamics (Expr)
variable {word u₀ v₀ : Expr}

theorem no_target (w : Window A B q d g) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
    (o : A.Ordered) (q0 : 2 ≤ q) (g0 : secondRow < g) (e : Empty A (q+d)) : ¬ Site B m u v := by
  rintro ⟨f,h,c⟩
  rcases lt_trichotomy f (q+d) with l|rfl|l
  · exact l.not_ge (e (issuer_before w.same.symm l c.source))
  · obtain ⟨_,p,l⟩ := w.raised
    have z := w.slide.carry (Nat.lt_succ_self _) p.bit
    rw [push_at,push_right p.left.le] at z
    exact test_end (at_next w.ord z) (((first_lt.trans g0).trans l).trans_le (raised _ _ _)) _ _ c.strict
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ f by omega)
  obtain ⟨_,_,_,_,_,_,p,_⟩ := later_site w a b q0 o (by omega : q < j) c
  exact e.no_site o a.le p

theorem trial_early (f : First (code word) q d j) (g0 : secondRow < g)
    (head : word.val.take 3 = [1,2,4]) (t : ActualTrial word u₀ v₀ q d j g n) :
    Early (code u₀) (code v₀) q d := by
  have w := t.window
  have q0 := (t.finish.at_public w.ord w.top.bit g0).2
  have e := (pre_empty (code_order _) (relative head) f).prefix t.same (f.within (code_order _)).1.le
  have u : ∀ ⦃m x y⦄, ¬ Site (code u₀) m x y := fun ⦃_ _ _⦄ => e.no_site (code_order _) t.width.le
  have v : ∀ ⦃m x y⦄, ¬ Site (code v₀) m x y := fun ⦃_ _ _⦄ =>
      no_target w t.width t.width' (code_order _) q0 g0 e
  refine ⟨⟨fun ⦃_ _ _ _ _ _ _ _⦄ c => (u c.site).elim,fun ⦃_ _ _ _ _ _ _⦄ p => (u p).elim⟩,
    ⟨fun ⦃_ _ _ _ _ _ _ _⦄ c => (v c.site).elim,fun ⦃_ _ _ _ _ _ _⦄ p => (v p).elim⟩,
    fun ⦃_ _ _ _⦄ p => (u p).elim,fun ⦃_ _ _ _⦄ p => (v p).elim,?_,?_⟩
  · intro x m L h p l;exact (l.not_ge (e (issuer_before w.same.symm l p))).elim
  intro _ x m h p l
  have : x ≤ q := l.elim Eq.le (fun k => k.left.le)
  exact ((this.trans_lt w.last.earlier).not_ge (e p)).elim

def TrialResult (u v : Expr) (q d : ℕ) (g : Addr) :=
  Actual (code u) (left q d) ∧ Actual (code v) (right q d) ∧
  QuoteTrial (code u) (code v) q d g (quoteBody (code u) ((left q d).fill (code u)))
    (quoteBody (code v) ((right q d).fill (code v))) (priceStop (code u)) (priceStop (code v)) ∧
  HeadTrial (code u) (code v) q d (fees (left q d) (code u)) (fees (right q d) (code v))
    (priceStop (code u)) (priceStop (code v))

theorem actual_trial_result (f : First (code word) q d j) (top : SlotMax (code word) (q+d) q g)
    (g0 : secondRow < g) (head : word.val.take 3 = [1,2,4]) (use : publicAt (code word) q) :
    ∃ (u v : Expr) (n : ℕ), ActualTrial word u v q d j g n ∧ TrialResult u v q d g := by
  obtain ⟨u,v,n,t⟩ := actual_trial f top g0 head use
  have k := (trial_early f g0 head t).trial t.left t.right
  obtain ⟨a,p⟩ := (relative head).at_public (code_order _) top.bit g0
  obtain ⟨_,u0,v0⟩ := anchored q d p
  refine ⟨u,v,n,t,actual u0 (code_order _) t.start k.first k.firstNames,
    actual v0 (code_order _) t.finish k.second k.secondNames,trial_quote t k f top g0 head,?_⟩
  obtain ⟨_,_,y,_⟩ := t.certificate
  have h := k.bodies t.window t.width t.width' t.start (code_order _) p a t.here (virtual_smaller y).le
  exact h.heads t.window y t.width t.width' t.start (code_order _) t.left t.here a f t.same (code_order _) top.bit
end
end R5Z.Fee.Pieces.Forest.Active
