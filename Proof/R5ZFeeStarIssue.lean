import R5ZFeeStarPaid
/-! 在真正的 Sheet 上核准主次上界、已越组开价与末位可借发出者。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY OY.Projection Fee OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {α : Type} [LinearOrder α] [OrderBot α] {M : Sheet α}
  {A B : Table} {q d x i m j k : ℕ} {g h P G H : Addr} {a b : Row}

theorem issued_cases (y : Issued A i (P.tip q 0) h) :
    h = P ∨ h = P.tip q h.deg := by
  have t := (Table.loc y.1.1).root
  change h.q ≤ q at t
  have l : low h q = P.tip q 0 := y.2.2
  rcases t.eq_or_lt with e|e
  · cases h with
    | sky => exact (Table.pos y.1.1 rfl).elim
    | tip T n w =>
      rw [Addr.q_tip] at e
      subst n
      rw [Fee.low.eq_def,Addr.q_tip,if_neg (lt_irrefl _)] at l
      obtain rfl := (Addr.tip.inj l).1
      exact .inr rfl
  rw [Fee.low.eq_def,if_pos e] at l
  exact .inl (Addr.tip.inj l).1

theorem issued_degree (y : Issued A i h G) (pos : 0 < Level h) : G.deg ≤ Level h := by
  have f := y.2.2
  by_cases t : G.q < h.q
  · rw [Fee.low.eq_def,if_pos t] at f
    exact le_of_eq (congrArg Level f)
  cases G with
  | sky => exact Nat.zero_le _
  | tip U n w =>
    rw [Fee.low.eq_def,if_neg t] at f
    have e : U.deg = Level h := congrArg Level f
    have z : U ≠ .sky := fun v => by rw [← e,v] at pos;exact (lt_irrefl 0 pos)
    exact (((Addr.permits_iff z).mp (Table.valid y.1.1).2.2).le.trans_eq e)

theorem old_deg (M : Sheet α) (A : Table) (x : ℕ) (v : 0 < Level h) :
    (ofLex (M.old A x h)).1 < Level h := by
  rw [Sheet.old]
  cases e : cover A h.q x with
  | none => exact v
  | some r =>
    simp only [Sheet.issue]
    cases z : main A r h with
    | none => exact v
    | some g =>
      have b := issued_degree (main_some.mp z).1 v
      change g.deg - 1 < _
      omega

theorem old_band (c : M.Accepted A) (x : ℕ) (v : 0 < Level h) (u : Level h ≤ k+1) :
    M.old A x h ≤ lowFee k (M.name h.q) := by
  have b := old_deg M A x v
  have y := Sheet.old_limit c x h
  exact Prod.Lex.le_iff.mpr ((show (ofLex (M.old A x h)).1 ≤ k by omega).eq_or_lt.elim
    (fun e => .inr ⟨e,y⟩) Or.inl)

theorem opened (M : Sheet α) (r : Direct B q i) (p : B P P.q q) (v : 0 < P.deg)
    (y : B g q i) (b : P < g) :
    M.issue B i (P.tip q 0) = lowFee (P.deg-1) (M.name q) := by
  have a := Table.lower y (Loc.of_bit p) b.le
  have m : main B i (P.tip q 0) = some P := by
    apply main_some.mpr
    refine ⟨⟨⟨a,fun ⦃_⦄ t => r.2 ⟨_,t⟩⟩,v,?_⟩,?_⟩
    · rw [Addr.q_tip,Fee.low.eq_def,if_pos (Table.lt p)]
    intro h e
    exact (issued_cases e).elim (fun k => k.le) (fun k => k.trans_le (Addr.tip_lt _ _ _).le)
  have t : Continued B i P := ⟨_,_,b,y⟩
  simp [Sheet.issue,m,t]

theorem donor (o : B.Ordered) (u : Inside B i x) (r : Direct B q i)
    (n : B.BelowCol q (x+1)) (z : ¬ Inside B i (x+1)) : Direct B q (x+1) := by
  refine ⟨n,?_⟩
  intro j b
  by_contra! t
  rcases lt_trichotomy i j with l|e|l
  · have w := b.left
    have s : B.BelowCol i j := interval o u l (by omega)
    exact z (.inr (s.trans b))
  · exact z (.inr (e.symm ▸ b))
  have v : i ≤ x := u.elim (fun e => e.le) (fun e => e.left.le)
  exact t.not_ge (r.2 (interval o (.inr b) l (by omega)))

theorem Window.site (w : Window A B q d h) (t : q < x) (l : x ≤ q+d) :
    B.BelowCol (q+d) (x+d) := by
  obtain ⟨_,p,_⟩ := w.raised
  have e := w.slide.carry (Nat.lt_succ_self _) p.bit
  rw [push_at,push_right p.left.le] at e
  exact interval w.ord (.inr ⟨_,e⟩) (by omega) (by omega)

theorem GroupAt.past_end (v : GroupAt A B x q d a b P G) (w : Window A B q d h)
    (l : x ≤ q+d) (m : LastPaid B (x+d) (move q d b).2 (move q d b).1) : x < q+d := by
  have f := w.last.bound w.ord ((w.same.loc w.last.earlier).mp v.loc) v.start v.gap
    (v.low.trans_le v.bounds.lower)
  obtain ⟨_,p,k⟩ := w.raised
  have u := w.slide.carry (Nat.lt_succ_self _) p.bit
  rw [push_at,push_right p.left.le] at u
  refine l.lt_of_ne fun e => ?_
  subst x
  exact (shiftMono q d ((w.top.high f).trans_lt k)).not_ge (m.high u)

theorem Window.charge (w : Window A B q d h) (r : GroupAt A B x q d a b P G)
    (l : x ≤ q+d) (M : Sheet α) :
    ∃ i g, Direct B (q+d) (i+d) ∧ B g (q+d) (i+d) ∧ h.map (push q d) < g ∧
      posted M B (x+d) (move q d b) = [M.issue B (i+d) (b.1.map (push q d))] := by
  obtain ⟨i,g,v,u,y,e⟩ := w.supply r l
  have eq : (b.1.map (push q d)).q = q+d := by rw [r.low,Addr.map_tip,Addr.q_tip,push_at]
  have deg : (b.1.map (push q d)).deg = 0 := by rw [r.low,Addr.deg_map,Addr.deg_tip]
  have cover := cover_some.mpr (show Scope B (q+d) (i+d) (x+d) from ⟨v,u⟩)
  rw [posted]
  split
  next z =>
    have t := r.past_end w l z
    simp only [move,deg,if_true,Sheet.settleLow,eq,cover]
    split
    · exact ⟨_,_,v,y,e,rfl⟩
    next p =>
      have nx : B.BelowCol (q+d) (x+d+1) := by
        rw [show x+d+1 = (x+1)+d by omega]
        have j := v.1.left
        have k : i+d ≤ x+d := u.elim (fun h => h.le) (fun a => a.left.le)
        exact w.site (by omega) t
      have b' := donor w.ord u v nx (fun a => p (.inr a))
      simp only [eq,b',if_true]
      rw [show x+d+1 = (x+1)+d by omega]
      rw [show x+d+1 = (x+1)+d by omega] at b'
      obtain ⟨g,y',e'⟩ := w.over_image b' t
      exact ⟨_,_,b',y',e',rfl⟩
  simp only [move,Sheet.nominal,deg,if_true,Sheet.old,eq,cover]
  exact ⟨_,_,v,y,e,rfl⟩

end R5Z.Failure.FeeStar
