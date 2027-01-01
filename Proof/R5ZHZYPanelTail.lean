import R5ZHZYPanelEnd
set_option autoImplicit false
set_option maxHeartbeats 5400000
namespace R5ZHZYPanel
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle BoundedDef
open R4Forest R5WModelReview R5WChoose OneY.PairPTO.ACA Second R5WDescent R5WRegister R5ZHZYScan R5ZHZYScan.Times
open R5WArrivals (Test lift₁ lift₂)
open R5ZHZYCore (Clock RawData)
open R5ZHZYTrace (Run Tab Rules Expressed)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k b : ℕ}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d : Num V → Num V} {u : Num V → Old V} {M : Bare.Ground V}
  {X : Input M.toHeadData R d u (k+1) b} {D : Clock X}
  {B : Tab M.toHeadData (k+1)} {W : X.E → Row M.toHeadData} {F : Rules (k+1)} {a z : Old V}

local notation "H₀" => M.toHeadData

theorem tail {e : X.E} (later : ¬ before X.code 0 e) :
    (∀ t, t < e ↔ before X.code 0 t) ∨ ∃ t, Adjacent t e := by
  let S := {i : Fin (2*(b+1)+1) | ∃ t, t < e ∧ ofLex t.val = Sum.inr i}
  have core (t) (l : before X.code 0 t) : t < e := by
    apply lt_of_not_ge
    rintro le
    rcases le.eq_or_lt with rfl|lt
    · exact later l
    exact later (earlier X.code lt (grows _ l))
  by_cases non : S.Nonempty
  · obtain ⟨i,⟨t,l,r⟩,h⟩ := (Set.toFinite S).exists_maximalFor id S non
    refine .inr ⟨t,l,fun v a => le_of_not_gt fun u => ?_⟩
    have p : toLex (ofLex t.val) < toLex (ofLex v.val) := u
    rw [r] at p
    cases q : ofLex v.val with
    | inl j => rw [q] at p; exact (show ¬ toLex (Sum.inr i) < toLex (Sum.inl j) by simp) p
    | inr j =>
      rw [q] at p
      have lt : i < j := Sum.Lex.inr_lt_inr_iff.mp p
      exact lt.not_ge (h (j:=j) ⟨v,a,q⟩ lt.le)
  refine .inl (fun t => ⟨fun l => ?_,core _⟩)
  unfold before
  split
  · trivial
  next i h => exact (non ⟨i,t,l,h⟩).elim

variable (v : X.Done W) (same : ∀ e, before X.code 0 e → W e = D.rows B e)
  (raw : RawData D z) (run : Run F a B)

theorem from_window (v : X.Done W) {e : X.E} (l : X.startCut < e)
    (w : ∀ s, Window s (fun x => ∀ t, t < e → (W t).take x)) :
    Test H₀ {old} (X.plan.base W e).member := by
  have eq : (X.plan.base W e).member = (X.T W e).member := by
    funext x
    exact propext ⟨fun h => ⟨h,fun t => (l.ne' t).elim⟩,fun h => h.1⟩
  rw [eq]
  apply Test.unary
  · apply (v.visible.table (P:=X.plan) X.data).member.comp (fun x => (e,x))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact .inl rfl
    obtain rfl : j = X.layout.events.code := hj
    exact Term.const (X.layout.events.code e)
  intro s
  obtain ⟨t,r⟩ := w s
  exact ⟨t,fun x m => (r x m).trans (Plan.inter (P:=X.plan) (W:=W) e ⟨⟨_,l⟩⟩ x).symm⟩

include v same raw run in
theorem read (e : X.E) : Data M X.plan e := by
  have mid : Expressed B X.mid := by
    rw [← v.mid,same _ (by trivial)]
    exact D.expressed X.layout.stamp B (e:=middle X.code) (by trivial) 1
  exact data X (rank raw run) e (fun s => cursor X (window run mid) s e)

include v same raw run in
theorem members (gl : Bare.Global H₀ (k+2))
    (endBits : ∀ s, Window s (fun x => ∀ e, before X.code 0 e → (W e).take x))
    (e : X.E) : Test H₀ {old} (X.plan.base W e).member := by
  have acc (n : ℕ) : ∀ e, before X.code n e → Test H₀ {old} (X.plan.base W e).member := by
    induction n with
    | zero =>
      intro e l
      rcases (show X.startCut ≤ e from bottom _ _).eq_or_lt with h|h
      · subst e
        refine (Test.ofDef (R5WCrossStep.Safe.stock R X.names X.ad)).congr ?_
        exact fun _ => ⟨fun t => ⟨fun _ => t,fun i lt => ((bottom _ i).not_gt lt).elim⟩,fun t => t.1 rfl⟩
      exact from_window v h (window run (past v same raw e l))
    | succ n ih =>
      intro e l
      by_cases c : before X.code 0 e
      · have m : before X.code n e := by unfold before at c ⊢; split at c <;> trivial
        exact ih e m
      have h : X.startCut < e := (show X.startCut ≤ e from bottom _ _).lt_of_ne
        (by rintro rfl;exact c trivial)
      apply from_window v h
      rcases tail c with g|⟨t,adj⟩
      · simp only [g];exact endBits
      have bits := step v.run X.layout.stamp v.visible (fun _ x => R5WFreeze.support R x _)
        gl (v.visible.table X.data) (read v same raw run t) (ih t (earlier _ adj.1 l))
      refine (bits.congr ?_).window
      intro x
      constructor
      · intro m i lt
        rcases (adj.2 i lt).eq_or_lt with rfl|a
        · exact m
        exact (Plan.present v.run m).1.2 _ a
      exact fun m => m t adj.1
  exact acc (2*(b+1)+1) e (by unfold before;split;trivial;exact Fin.isLt _)

theorem edge {e : X.E} (later : X.startCut < e) (q : Data M X.plan e)
    (mem : Test H₀ {old} (X.plan.base W e).member) (name : Label H₀) :
    Square V (R5ZHZYScan.Edge (X.T W e) name) := by
  have a : R5WArrivals.Var {old} (old (V:=V)) := rfl
  have t : Test H₀ (up {old} old) (fun z => R5ZHZYScan.Edge (X.T W e) name z.1 z.2) := by
    have m : Test H₀ {old} (X.T W e).member :=
      mem.congr fun _ => ⟨fun h => ⟨h,fun l => (later.ne' l).elim⟩,fun h => h.1⟩
    exact (lift₁ (x:=Prod.snd) (m.and (q.fixed name)) (R5WArrivals.Var.snd _ _)).and
      (lift₂ (x:=Prod.snd) (y:=Prod.fst) q.key (R5WArrivals.Var.snd _ _) (a.fst _))
  intro s
  obtain ⟨w,d,h⟩ := t.approx s
  obtain ⟨g,l⟩ := R5ZHZYScan.square H₀ (P:=fun x y => w (x,y)) d s
  refine ⟨g,fun x y mx my => (l x y mx my).trans (h (x,y) ?_)⟩
  rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
  · exact my
  obtain rfl : j = old := hj
  exact mx
end
end R5ZHZYPanel
