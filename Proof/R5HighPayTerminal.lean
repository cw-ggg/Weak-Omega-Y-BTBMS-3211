import R5HighPayRows
import R5HighPayMove
import R5WReadBody

/-! 初始交、全付、同一签发的读回及终切。各表是否有降列不属于执行数据。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5HighPay
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open HeadClock HullTriangle R5WDescent R5HighCuts BoundedDef R5WChoose R4Forest
open R5HighFuse (Base)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E K S L J : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] [LinearOrder S] [LinearOrder L] [LinearOrder J]
  {T : E → Fibre H K S} {C : Events V E} {P : Inputs H} {first : E} {m k : ℕ}
  {Z : Table (Old V) Unit L J}

/-- 行序号加上 k+1 个表内坐标只用于证明归纳。签发名不占键位。
    `run` 读的是历史和内部有限依赖路，`inter` 只用严格早事件。
    `least` 的前件限于有候选的事件，空事件可取底名。 -/
structure Run (P : Inputs H) (C : Events V E) (T : E → Fibre H K S)
    (Z : Table (Old V) Unit L J) (first : E) (m k : ℕ) where
  clock : Clock H C (k+2)
  mid : E
  last : E
  bottom : ∀ e, first ≤ e
  len : Old V → Num V
  cuts : Cursors H T
  β : E → Label H
  marks : O H → E → Prop
  table : TableData C T
  names : FirstNames H C β
  sheet : Sheet C T β
  least : letI := numOrder H
    letI := numBot (H := H) P.h
    ∀ e, (∃ a v, (T e).candidate P.D a v) → (T e).leastBad P.D (β e)
  small : Def V (up {C.code} mark) (fun z => marks z.2 z.1)
  run : P.Runs T β marks
  inter : ∀ e, Nonempty (Set.Iio e) → ∀ x, (T e).member x ↔
    ∀ u, u < e → (P.event T β marks u).selected x
  storage : Stored P.slots
  frozen : ∀ e x, (T e).member x → (T e).name x = ⊥ ∨
    ∃ j t, P.slots.atSlot x j t ∧ (T e).name x = ↑t
  prices : ∀ c : Carrier T, c.chosen = (fun e => (P.event T β marks e).selected) →
    Nonempty (Rows c cuts first mid last len m k)
  trace : ChoiceTrace P T
  size : ∀ e x y, P.p.rank x ≤ P.p.rank y → (T e).size x ≤ (T e).size y
  move : ∀ u t, u < t → (∀ g, g < t → g ≤ u) → Shift (T u) (T t) (β u)
  change : ∀ a, (∀ e, marks a e) → ∀ u t, u < t → (∀ g, g < t → g ≤ u) →
    Shift (T u) (T t) ↑a
  send : ∀ c : Carrier T, c.chosen = (fun e => (P.event T β marks e).selected) →
    ∀ a, (∀ e, marks a e) → Senders c β a
  initialTrace : WindowTrace P T β
  localTrace : ∀ a, (∀ e, marks a e) → WindowTrace P T (fun _ => ↑a)
  body : letI := numOrder H
    letI := numBot (H := H) P.h
    (∀ y, (P.event T β marks first).selected y → (T first).selected P.D y) →
    ∀ a g, (∀ e, marks a e) → zero H < a → Issued H a g →
      Graph.OnDomain (part V) g (NatPlus.wObj H) →
      (∀ n x, At H g n x → cuts.cut last x = len x ∧ (T last).name x = ⊥ ∧
        (∀ e, (P.event T β marks e).selected x ∧ (T e).name x < ↑a) ∧
        ∀ j t, P.slots.atSlot x j t → t < a) →
      Nonempty (R5WRead.Body P.D (T first) (T last) Z P.slots a (fun r => ∃ n, At H g n r))

def Seed (P : Inputs H) (T : E → Fibre H K S) (first : E) : Prop :=
  letI := numOrder H
  letI := numBot (H := H) P.h
  ∃ a v, (T first).candidate P.D a v

/-- 末切的全交已无父，读回得到的同一正名在末切却仍有候选。 -/
theorem Run.noSeed (B : Base H) (r : Run P C T Z first m k) : ¬ Seed P T first := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  intro seed
  obtain ⟨c,_,_,taken,sel⟩ := P.assemble r.run r.small r.inter r.frozen r.least
  obtain ⟨rows⟩ := r.prices c sel
  have bot (e) (none : ∀ u, ¬u < e) : e = first :=
    le_antisymm (le_of_not_gt (none _)) (r.bottom _)
  obtain ⟨d,q⟩ := prepare P B r.sheet r.trace r.least taken
  have init := R5HighPay.initial B P.h c r.cuts r.clock r.names P.p
    P.D P.adm q (limits P B r.sheet r.trace r.initialTrace d) (fun e h => by rw [bot e h]; exact seed) r.move
  obtain ⟨_,best,pick,_⟩ := init r.last
  have ad : Admissible H (d r.last) := by rw [← P.adm]; exact best.valid.1
  have rd := P.readable B.names r.table r.sheet r.small
  have ind : InductFlags (P.event T r.β r.marks) := fun a => r.clock.induction
    (rd.kept_def (π := id) (fun _ h => .inl h) (fun _ => a) (Term.const _))
  obtain ⟨a,g,ticket,rep,pos,_,high,hold,active⟩ := retained B.vl r.storage
    (flags P r.run sel r.frozen) ind rows.top ad pick (zero H)
  have keeps (e) := (r.run e a).mpr (hold e)
  have selected (y) (h : (P.event T r.β r.marks first).selected y) : (T first).selected P.D y := by
    apply replacement P B r.table r.trace r.size (β := r.β) (F := r.marks) first y
    rw [← taken,sel]
    exact h
  obtain ⟨body⟩ := r.body selected a g keeps pos ticket rep.1 (by
    intro n x loc
    obtain rfl := (rep.2 n x).mp loc
    have mem := c.subset _ _ (pick n)
    refine ⟨rows.finish mem,rows.spent mem,fun e => ?_,high n⟩
    exact ⟨(flags P r.run sel r.frozen).chosen _ _ (active e n).1,(active e n).2⟩)
  obtain ⟨v,start,_⟩ := R5WRead.readback B.names P.h ticket rep
    (ok := fun x => ∃ n, At H g n x) (fun n => ⟨n,(rep.2 _ _).mpr rfl⟩) high
    P.D P.adm body best.valid.2.2
  obtain ⟨col⟩ := column P B r.table r.trace r.size a keeps (r.change a keeps)
    (r.send c sel a keeps) taken
  have good := R5HighPay.special B P.h c r.cuts r.clock P.p a P.D P.adm (fun e => (init e).1)
    col (limits P B (Sheet.fixed (r.table.pool ↑a)) r.trace (r.localTrace a keeps) col.out)
    (fun e h => by rw [bot e h]; exact ⟨v,start⟩) r.last
  exact rows.noPositive P.D a _ good.valid

#print axioms Run.noSeed
end R5HighPay
