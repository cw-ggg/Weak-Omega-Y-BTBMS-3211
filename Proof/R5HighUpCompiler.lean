import OneYTruth.Gap.CompCompiler
import OneYTruth.OmegaPTO.PublicInitial
import OneYTruth.OmegaPTO.Seven

/-! 固定递归谓词数的编译。保留公平带数和弱端的具体第一步。 -/
set_option autoImplicit false
namespace R5HighUp
open OmegaY OmegaY.PTO OmegaY.Expansion Ordinal
open OmegaY.PTO.Table OmegaY.PTO.Table.Ledger
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
noncomputable section
variable {K r p : ℕ} {S : Signature K r p} {Q : Declared.Order}

/-- 只需证明这一条补齐关系在正规化模型上的归纳。 -/
def InductionIn (S : Signature K r p) (Q : Declared.Order) : Prop :=
  ∀ {N R O : Type} [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]
    (B : Frame K r p N R O), Good B S → Induct B.sets (Declared.padded B.test Q.dom Q.rel)

theorem refute (h : InductionIn S Q) : Refute (theory S) (target Q.full) := by
  apply Aux.complete
  intro B t a
  letI := t.lawful.order
  let C := t.lawful.norm
  have v : C.valid (F.numbers (inductionOn (indexOf Q.full.index))) := by
    intro x
    rw [C.challenge t.good.n,C.agreement t.good.n Q t.good.truth x]
    exact h C t.good
  have f := (t.lawful.valid _).mp v
  exact Claim.neg.mp (a _ (List.mem_singleton_self _)) (f _)

theorem finite (h : InductionIn S Q) :
    ∃ T : Theory K r p, T.Finite ∧ T ⊆ theory S ∧ Refute T (target Q.full) :=
  (refute h).finite

/- 依 CompCompiler.Aux.compiles 的构造，保留其隐藏的带数。 -/
open OmegaY.PTO.Gap.Comp in
theorem fixed (P : Presentation) (d : Refute (theory S) (target P)) :
    Challenge.Realizes (K+1) (r+4) P.lt := by
  intro X order wf W strong
  obtain ⟨A⟩ := Anchors.frame W 0
  let D := max 20 (Finset.univ.sup fun i => (S.body i).shape.depth)
  have depth (i) : (S.body i).shape.depth ≤ D :=
    le_trans (Finset.le_sup (f:=fun i => (S.body i).shape.depth) (Finset.mem_univ i))
      (le_max_right _ _)
  let T : Setup K r p D X := ⟨W,strong,A,S,depth,le_max_left _ _,P.lt⟩
  exact ⟨_,⟨machine P.lt W.E (T.start P rfl d)⟩⟩

theorem ceiling (d : Refute (theory S) (target Q.full)) :
    Q.full.otp ≤ mu (K+1) (r+5) := by
  rw [show r+5 = (r+4)+1 from rfl,← Fair.type_eq_mu]
  exact fair_ceiling (Challenge.compiles (D:=Q.full) (fixed Q.full d))

-- 仅取 R5MapWeakCofinalWidth 的 fire 和 width_bound 两个引理，独立于其他逐层界。
theorem fire (k r : ℕ) (pos : 0 < k) :
    Nonempty (Sentinel k r (child (root (k+1)) (r+6+4*7))) := by
  let m := r+6+4*7
  let v := child (root (k+1)) m
  have run := Dynamics.next_diagram_run (root (k+1)).val m
  obtain ⟨size,h⟩ := Public.supply (K:=k) run
  obtain ⟨p⟩ := Public.layout (r:=r) (n:=7) pos h size
  have start : Marked k r 7 (complete k) 6 v := by
    have vt : p.v ≤ p.t := by rw [Fin.le_def,p.anchor,p.sentinel]; omega
    have tw : p.t < p.w := by rw [Fin.lt_def,p.succ1]; omega
    exact ⟨_,p.S.ledger,p.t,p.w,Dynamics.diagram_build _,(seed_support k m run).1,
      p.tracks 6 (by decide),(p.pair vt tw).2⟩
  refine ⟨⟨Marked k r,start,?_⟩⟩
  intro n m M P x s e mark travel y l
  obtain ⟨cost,f⟩ := run_travel (canPay k r) travel
  obtain ⟨w,⟨q⟩,a⟩ := mark.ready cost
  rw [Nat.add_comm cost 1] at q
  obtain ⟨z,⟨b⟩,path⟩ := f q
  obtain ⟨u,t,d⟩ := b.reset l
  exact ⟨u,t,(desc_path path d).trans a⟩

theorem width_bound (k r : ℕ) (pos : 0 < k) :
    mu k (r+1) ≤ rho (child (root (k+1)) (2*r+38)) := by
  rw [← Fair.type_eq_mu]
  obtain ⟨z⟩ := (Fair.program k r).plays
  obtain ⟨g⟩ := fire k (2*(r+1)+1) pos
  apply (z.run (Fair.address k r) g).bound.trans
  rw [show 2*r+38 = 2*(r+1)+1+6+4*7+1 by omega]
  exact Order.succ_le_iff.mpr ((PTO.rho_lt_iff _ _).mpr (Public.earlier k _))

theorem program_bound (d : Refute (theory S) (target Q.full)) :
    Q.full.otp ≤ rho (child (root (K+2)) (2*(r+4)+38)) :=
  (ceiling d).trans (width_bound (K+1) (r+4) (Nat.succ_pos _))

end
end R5HighUp
