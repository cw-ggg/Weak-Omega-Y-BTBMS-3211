import R5TriTargetRank
import YNext.WeakBounds

/-! The all-r estimate and the five-leaf test for the supremum. -/
set_option autoImplicit false
namespace R5TriTarget
open IBLP IBLP.WF030 IBLP.Shift YNext.TreeBook OmegaY.PTO OmegaY.PTO.Gap GapStudy
variable {K : ℕ} {C : Frame → Diagram → Prop}

/-- Increasing the arity absorbs every finite number of rounds at the old arity. -/
theorem one_round (K : ℕ) : b (K+1) ≤ mu (K+1) 1 := by
  refine (Fair.seed_le K).trans (Ordinal.iSup_le fun r => ?_)
  rw [Fair.type_eq_mu]
  exact mu_arity _ _

/-- No assumption about a limit ordinal is needed for the cancellation. -/
theorem cancel_succ (K : ℕ) {a : Ordinal.{0}} (h : b (K+1) ≤ Order.succ a) : b (K+1) ≤ a := by
  refine (Fair.seed_le K).trans (Ordinal.iSup_le fun r => ?_)
  exact Order.lt_succ_iff.mp ((fixed_fair_lt K r).trans_le h)

/-- Five leaves per column suffice for the global lower comparison. -/
theorem Root.five (s : Root K 0 C) (g : Closure K C) (k : 0 < K) :
    b K ≤ R (op (F K) 8) := by
  cases K with
  | zero => omega
  | succ n =>
    obtain ⟨X,p,h⟩ := s
    have a := branch (n+1) 0
    exact (cancel_succ n ((one_round n).trans (g.bound k (a.trans p) h))).trans (path_le_rank a p)

theorem Root.interval (s : Root K 0 C) (g : Closure K C) (k : 0 < K) :
    b K ≤ R (op (F K) 8) ∧ R (op (F K) 8) < R (F K) ∧ R (F K) < b (K+2) :=
  ⟨s.five g k, branch_lt K 0, YNext.Omega.F_strict K k⟩

/-- For the sharper fixed-K inequality it suffices to start all r without any path-length bound. -/
theorem all_rounds (s : ∀ r, Root K r C) (g : Closure K C) (k : 0 < K) :
    b (K+1) ≤ R (F K) := by
  refine (fixed_fair_lub K).2 ?_
  rintro _ ⟨r,rfl⟩
  exact (Fair.type_eq_mu K r).trans_le ((s r).bound g k)

theorem Start.interval (s : Start K C) (g : Closure K C) (k : 0 < K) :
    b (K+1) ≤ R (F K) ∧ R (F K) ≤ Thin.Bare.pto (Window.single K) ∧
    Thin.Bare.pto (Window.single K) ≤ Original.G K k ∧ Original.G K k ≤ mu (K+1) 7 ∧
    mu (K+1) 7 < b (K+2) :=
  ⟨all_rounds s.root g k,YNext.Omega.F_interval K k⟩

theorem Start.twenty (s : Start (K+1) C) (g : Closure (K+1) C) (k : 0 < K) :
    Original.G K k < R (op (F (K+1)) 20) :=
  (YNext.Omega.F_interval K k).2.2.1.trans_lt (s.strict g (by omega) 6)

theorem leaf_lt (K : ℕ) : R (F K) < R J := by
  have h : R (F K) < R (F (K+2)) := F_mono (by omega)
  rw [J_sup]
  exact h.trans_le (Ordinal.le_iSup _ K)

/-- The predicates may be chosen separately for each arity. -/
def Realized (K : ℕ) := ∃ C T, Local K C T ∧ Root K 0 C

theorem Realized.interval (h : Realized K) (k : 0 < K) :
    b K ≤ R (op (F K) 8) ∧ R (op (F K) 8) < R (F K) ∧ R (F K) < b (K+2) := by
  obtain ⟨_,_,g,s⟩ := h
  exact s.interval g.closure k

/-- Only a cofinal family of arities is required. -/
theorem by_closure (u : ∀ n : ℕ, ∃ K C, n < K ∧ Closure K C ∧ Root K 0 C) :
    omegaType = R J := by
  refine le_antisymm ((seeds_cofinal 1).2 ?_) YNext.Omega.J_upper
  rintro _ ⟨n,rfl⟩
  obtain ⟨K,_,l,g,h⟩ := u n
  obtain ⟨a,b,_⟩ := h.interval g (by omega)
  exact (b_strict.monotone l).trans (a.trans ((b.trans (leaf_lt K)).le))

theorem cofinal (u : ∀ n : ℕ, ∃ K, n < K ∧ Realized K) : omegaType = R J := by
  apply by_closure
  intro n
  obtain ⟨K,l,C,_,g,s⟩ := u n
  exact ⟨K,C,l,g.closure,s⟩

theorem exact_J (u : ∀ K, 0 < K → Realized K) : omegaType = R J :=
  cofinal fun n => ⟨n+1,Nat.lt_succ_self n,u _ (by omega)⟩

theorem address : fromLimit 0 [3,0,1,1,1] = J := J_eq

theorem exact_address (u : ∀ K, 0 < K → Realized K) :
    omegaType = R (fromLimit 0 [3,0,1,1,1]) := by rw [address]; exact exact_J u

end R5TriTarget
