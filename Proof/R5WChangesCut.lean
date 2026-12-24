import R5WChangesBook
import R5WChangesPanel
import R5WChangesAudit

/-! New labels and strict costs are read from frozen addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5WChanges
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze
open R5WHistory (Answer Parent Listed Attached reply)
noncomputable section
variable {U X A C K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder A] [LinearOrder C] [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {E : Events V (R5WChart.Event P)} {F : Setup E H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y f : Old V} {z w i j l k : Num V} {a b : O H} {e : R5WChart.Event P}

/-- Effective price lengths may end at the bare prefix. Physical comparison
still reads the complete row, including unpriced positive entries. -/
def PhysicalRow (panel : Panel R B (F.actual (view V g)) A C) :=
  ∀ t r, (F.actual (view V g) t).member r → ∀ p h, Load R H r p h →
    B.cut t r < len R (head R p) → panel.cell r (B.cut t r) ≠ ⊥

theorem actual_lt (l : same R w z) (lt : phys R w < phys R z) : col R w < col R z := by
  unfold phys R5WPool.number at lt
  rw [show R5WPool.bottom R (loc R w) = R5WPool.bottom R (loc R z) from l.2] at lt
  exact (R5WBlocks.shift_strict R _).lt_iff_lt.mp lt

theorem actual_charge (l : same R w z) (lt : phys R w < phys R z) (h : col R z < len R (word R z)) :
    charge R (loc R z) < charge R (loc R w) := by
  have eq (p) : loc R p = site R (word R p) (R5WBranches.base R p) (col R p) := by
    unfold site word R5WBranches.base col layer R5WPool.bottom;rw [R.pair_unpair,R.pair_unpair]
  rw [eq z,eq w,l.1,l.2]
  exact charge_strict R _ (actual_lt l lt) h

variable (m : Matches R names ad B keys F)
include m

theorem name_at (e : R5WChart.Event P) (x : Old V) :
    (F.raw e).name x = R5WFreeze.label R H x (B.cut e x) := by rw [m.table];rfl

theorem lower_size {p : Ranking H} (cost : F.p = rank R names p) (l : Load R H x z f)
    (h : col R z < len R (word R z)) (r : Record R H x z i y) (lt : i < phys R z) :
    (F.raw e).size x < (F.raw e).size y := by
  obtain ⟨w,t,l',eq,rfl,_⟩ := r
  rw [m.table];change F.p.size x < F.p.size y
  rw [cost,rank_at R names p l,rank_at R names p l']
  exact cast_order R names (actual_charge eq lt h)

variable {panel : Panel R B (F.actual (view V g)) A C} (rows : PhysicalRow panel)
include rows

theorem readable (me : (F.actual (view V g) e).member y) (load : Load R H y w f)
    (cp : Copy R H x y (phys R w)) (h : Answer R (head R w) (B.cut e y) j) :
    used R H x j ∧ lookup R H x j = (F.raw e).name y ∧ ∀ i, j = R.S i → i < phys R w := by
  by_cases lt : B.cut e y < len R (head R w)
  · obtain ⟨p,t⟩ := WithBot.ne_bot_iff_exists.mp (rows e y me w f load lt)
    have labelEq : (F.raw e).name y = ↑(ofLex p).1 := by
      change (F.actual (view V g) e).name y = _
      rw [panel.name _ _ me,← t];rfl
    have a := labelEq
    rw [name_at m,label_iff] at a
    obtain ⟨q,r,lr,i,pr,slot⟩ := a
    obtain ⟨rfl,rfl⟩ := Load.unique R load lr
    obtain rfl := (h.parent _).mpr pr
    have l := (load.1 _ _ slot).1
    have s := (cp _ l _).mp ((Load.slot R load).mpr slot)
    refine ⟨.inr ⟨_,_,rfl,s⟩,(here R s).trans labelEq.symm,fun i' e => ?_⟩
    exact R.succ_injective e ▸ l
  obtain rfl := (h.resolve_left fun a => lt a.1).2
  rw [none,name_at m]
  refine ⟨.inl rfl,?_,fun i t => ((R5WBlocks.zero_le R i).not_gt ((R5WBlocks.next R).mp t.ge)).elim⟩
  rcases support R y (B.cut e y) (H := H) with eq|⟨_,_,_,eq⟩
  · exact eq.symm
  obtain ⟨_,_,r,_,a,_⟩ := (label_iff R).mp eq
  exact (lt ((Load.unique R r load).1 ▸ a.1)).elim
end
end R5WChanges
