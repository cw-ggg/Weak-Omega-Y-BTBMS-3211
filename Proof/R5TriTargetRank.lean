import R5TriTargetRound

/-! Accessibility of the realized Down tree and its comparison with native diagrams. -/
set_option autoImplicit false
namespace R5TriTarget
open IBLP IBLP.WF030 IBLP.Shift YNext.TreeBook OmegaY.PTO
variable {K r : ℕ} {A : Frame} {X Y : Diagram} {C : Frame → Diagram → Prop}

theorem desc_path (p : IBLP.Path D X) (d : Descent Y X) : IBLP.Path X Y := by
  induction d with
  | single t => exact (sound030.ofPath p).pathOfChild t
  | tail _ t ih =>
    have q := (sound030.ofPath p).pathOfChild t
    exact q.trans (ih (p.trans q))

theorem Closure.rank (g : Closure K C) (p : IBLP.Path D X) (h : C A X) :
    ∃ e : Acc (Down K) A, e.rank ≤ R X := by
  suffices u : ∀ a : Ordinal.{0}, ∀ B Y, IBLP.Path D Y → C B Y → R Y = a →
      ∃ e : Acc (Down K) B, e.rank ≤ a from u _ A X p h rfl
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro B Y q t e
    have next : ∀ E, Down K E B → ∃ v : Acc (Down K) E, v.rank < a := by
      intro E d
      obtain ⟨Z,u,l,w⟩ := g q t d
      have z := l.trans_eq e
      obtain ⟨v,b⟩ := ih _ z E Z (q.trans u) w rfl
      exact ⟨v,b.trans_lt z⟩
    refine ⟨.intro B (fun E d => (next E d).choose),?_⟩
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun i => Order.succ_le_iff.mpr (next _ i.property).choose_spec

theorem Closure.bound (g : Closure K C) (k : 0 < K) (p : IBLP.Path D X)
    (h : C (initial K r) X) : mu K (r+1) ≤ Order.succ (R X) := by
  obtain ⟨e,l⟩ := g.rank p h
  exact (measure K r k e).trans (Order.succ_le_succ l)

theorem branch (K r : ℕ) : IBLP.Path D (op (F K) (2*r+8)) :=
  (F_path K).next _ ((sound030.ofPath (F_path K)).always _)

theorem branch_lt (K r : ℕ) : R (op (F K) (2*r+8)) < R (F K) :=
  step_lt (sound030.ofPath (F_path K)) ⟨List.ne_nil_of_length_pos (by rw [F_len]; omega),_,rfl⟩

theorem Root.bound (s : Root K r C) (g : Closure K C) (k : 0 < K) :
    mu K (r+1) ≤ R (F K) := by
  obtain ⟨X,p,h⟩ := s
  have a := branch K r
  exact (g.bound k (a.trans p) h).trans
    (Order.succ_le_iff.mpr ((path_le_rank a p).trans_lt (branch_lt K r)))

theorem Start.root (s : Start K C) (r : ℕ) : Root K r C := by
  obtain ⟨Z,X,d,t,h⟩ := s r
  exact ⟨X,desc_path (branch K r) (t.trans d),h⟩

theorem Start.strict (s : Start K C) (g : Closure K C) (k : 0 < K) (r : ℕ) :
    mu K (r+1) < R (op (F K) (2*r+8)) := by
  obtain ⟨Z,X,d,t,h⟩ := s r
  have a := branch K r
  have b := a.trans (desc_path a d)
  have w := g.bound k (b.trans (desc_path b t)) h
  exact (w.trans (Order.succ_le_iff.mpr (des_lt (sound030.ofPath b) t))).trans_lt
    (des_lt (sound030.ofPath a) d)

end R5TriTarget
