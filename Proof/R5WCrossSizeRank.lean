import R5WCrossSizePath
import R5WFreezePriority
import R5WTerminalPay

/-! 数码和冻结记录共用权重，两表各保留原来的消歧码。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5WCrossSize
open R5WInternal R5WCode R5WPool R5WBranches R5WFreeze OneY.PairPTO.ACA Second Function
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WDescent R4Forest R5WRegister
open _root_.OmegaY.PTO.Gap.Thin.Canonical BoundedDef HullTriangle
noncomputable section
variable {U K X : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {d : Num V → Num V} {p q : Ranking H} {z w : Num V} {x y f : Old V}

def Priced (H : HeadData V) (p : Ranking H) := ∀ z,
  p.size (numeral H z) = HeadClock.cast H (weight R z) ∧ p.code (numeral H z) = HeadClock.cast H z

theorem graph (names : BareRun.Named H) : R5WRead.NumGraph V (weight R) := run_graph R names weight_pr

theorem reprice (names : BareRun.Named H) (a : R5WPool.Priced H R q) :
    ∃ p : Ranking H, Priced R H p ∧ p.code = q.code := by
  have ev := patch_eval (H := H) (graph R names) q.sizeDef
  refine ⟨⟨_,q.code,ev,q.codeDef,q.inj⟩,fun i => ⟨patch_at _ _ _,(a i).2⟩,rfl⟩

theorem on_numbers (names : BareRun.Named H) (a : Priced R H p) {P : Old V → Prop}
    (num : ∀ x, P x → ∃ i, x = numeral H i) :
    Nonempty (R5WSeed.OnClosed V P (fun x y => p.rank x ≤ p.rank y)) := by
  have x := weight_pr.comp Raw.PR.id.left
  have y := weight_pr.comp Raw.PR.id.right
  obtain ⟨_,⟨f⟩,e⟩ := R5WBlocks.rule R names ((x.lt y).or ((x.eq y).and (Raw.PR.id.right.lt Raw.PR.id.left).neg))
  refine ⟨_,f,?_⟩
  intro r s h g
  obtain ⟨i,rfl⟩ := num _ h
  obtain ⟨j,rfl⟩ := num _ g
  have c := cast_order R names
  refine (e i j).trans ?_
  simp only [R.left_pair,R.right_pair,Ranking.rank,Prod.Lex.le_iff,ofLex_toLex,
    (a _).1,(a _).2,c.lt_iff_lt,c.le_iff_le,c.injective.eq_iff,not_lt]

theorem closed_size {m : Nat} (names : BareRun.Named H) (a : Priced R H p)
    (phy : R5WInternal.Physical R m (R.left z)) (r : R5WCrossStep.Below R z w) :
    p.size (numeral H w) < p.size (numeral H z) := by
  rw [(a _).1,(a _).1];exact cast_order R names (below R phy r)

theorem cost (names : BareRun.Named H) : Bare.Endpoint.Local.Eval H {old} mark
    (fun x => HeadClock.cast H (weight R (R5WFreeze.address R H x))) := by
  have c := R5WFreeze.Safe.column_read R names weight_pr
  refine (c.fst mark).bind (Bare.Endpoint.Local.numbers H) (S := fun z => HeadClock.cast H z.2 = z.1.2) ?_
  exact R5WFreeze.Safe.eq_mark (x := fun z : (Old V × O H) × Num V => HeadClock.cast H z.2) (y := fun z => z.1.2)
    (Bare.Endpoint.Local.Term.snd H _ _) ((Bare.Endpoint.Local.Term.snd H _ _).fst _)

def rank (names : BareRun.Named H) (p : Ranking H) : Ranking H :=
  ⟨fun x => HeadClock.cast H (weight R (R5WFreeze.address R H x)),p.code,(cost R names).forget,p.codeDef,p.inj⟩

theorem rank_at (names : BareRun.Named H) (p : Ranking H) (h : Load R H x z f) :
    (rank R names p).size x = HeadClock.cast H (weight R z) :=
  congrArg (fun i => HeadClock.cast H (weight R i)) (address_eq R h)

theorem priority {n : Nat} (M : Thin.Model true (n+1) V) (names : BareRun.Named M.toHeadData) :
    ∃ p : Ranking M.toHeadData,
      R5WChoose.OnSquares M (fun x y => (rank R names p).rank x ≤ (rank R names p).rank y) := by
  obtain ⟨p,s⟩ := Safe.catalogue M
  refine ⟨p,Safe.square ?_⟩
  have d := Safe.compare (cost R names)
  have a := Safe.converse (P := fun x y => (rank R names p).size x < (rank R names p).size y) d
  have b := Safe.converse (P := fun x y => p.code x < p.code y) (Safe.compare s)
  refine (d.or ((d.neg.and a.neg).and b.neg)).congr ?_
  intro z
  rw [Ranking.rank,Ranking.rank,Prod.Lex.le_iff,ofLex_toLex,ofLex_toLex]
  change _ ↔ _ ∨ _ ∧ p.code z.1 ≤ p.code z.2
  simp only [not_lt]
  exact or_congr Iff.rfl (and_congr ⟨fun v => le_antisymm v.2 v.1,fun v => ⟨v.ge,v.le⟩⟩ Iff.rfl)

variable {n : Nat} [LinearOrder K] {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {e : R5WChart.Event P} {i : Num V}
variable (m : Matches R names ad B keys F) (costF : F.p = rank R names p)
include m costF

theorem sizes (l : Load R H x z f) {g : Old V} (r : Load R H y w g) (lt : weight R w < weight R z) :
    (F.raw e).size y < (F.raw e).size x := by
  rw [m.table];change F.p.size y < F.p.size x
  rw [costF,rank_at R names p r,rank_at R names p l]
  exact cast_order R names lt

theorem lower_size (l : Load R H x z f) (h : col R z < len R (R5WBranches.word R z))
    (r : R5WChanges.Record R H x z i y) (lt : i < phys R z) : (F.raw e).size x < (F.raw e).size y := by
  obtain ⟨w,t,l',eq,rfl,_⟩ := r
  exact sizes R m costF l' l (same R eq.1 (R5WChanges.actual_lt eq lt) (by rw [eq.1];exact h))

/-- 跨层重读可复用同出口的旧日志。大小只使用真实的先祖关系。 -/
theorem sender {k : Nat} (phy : R5WInternal.Physical R k (R.left z))
    (l : Load R H x z f) (st : R5WCrossStep.Below R z w)
    (a : Reply R (head R z) i) (b : Reply R (head R w) i)
    (cp : R5WTerminal.CopyAt H x (numeral H w) y) : (F.raw e).size y < (F.raw e).size x := by
  have r := R5WTerminal.load_copy l cp (R5WCrossStep.Below.lt R st)
    (fun _ h => reply_unique R a h ▸ b)
  exact sizes R m costF l r (below R phy st)

theorem pay_size (l : Load R H x z f) (st : Step R i z) (lt : col R z < col R w) (s : Step R i w)
    (cp : R5WTerminal.CopyAt H x (numeral H w) y) : (F.raw F.first).size y < (F.raw F.first).size x := by
  have a := R5WChanges.same_step st
  have b := R5WChanges.same_step s
  have d : phys R z < phys R w := by
    change add R (R5WBranches.base R z) _ < add R (R5WBranches.base R w) _
    rw [← a.2,← b.2];exact R5WBlocks.shift_strict R _ lt
  have r := R5WTerminal.load_copy l cp d (fun _ h => reply_unique R st.2.2.2.2 h ▸ s.2.2.2.2)
  exact sizes R m costF l r (same R (a.1.symm.trans b.1) lt (by rw [← a.1];exact s.2.1))
end
end R5WCrossSize
