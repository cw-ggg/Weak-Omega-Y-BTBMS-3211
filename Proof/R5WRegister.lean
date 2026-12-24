import R5WRegisterCarrier

/-! One schedule trace, one table and one register, followed by the
physical conditions for the descent argument. -/
set_option autoImplicit false
namespace R5WRegister
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder E] {C : Events V E} [LinearOrder K]
  {T : E → Fibre H K S} {A : Raw (Tests V)} {n : ℕ}
open R5WLogic
variable (M : Thin.Model true (n+1) V) {L J : Type}

theorem execute (P : Setup C M.toHeadData n K S) :
    ∃ g, P.run g ∧ Clean V P.grid.d g ∧
      ∃ (N : Num V) (F : PacketTower.Data M.toHeadData (n+2) N) (B : Finset U)
        (s : R5WClock.Schedule F B 5), ∀ p q, p < q →
        ∃ h, Mem V h (F.L (s.start q)) ∧ Valid V P.rule P.grid.d (time P.grid p) h ∧
        ∀ i, Mem V i P.grid.d → Levels.Through V (time P.grid p) i →
          ∀ x, view V h i x ↔ view V g i x := by
  obtain ⟨g,v,c,N,F,B,s,w⟩ := five M P.grid P.low
  refine ⟨g,v,c,N,F,B,s,fun p q l => ?_⟩
  obtain ⟨h,m,r⟩ := w p q l
  exact ⟨h,m,r,fun i mi t => coherent M.toHeadData P.grid.grid.2.2.1
    (.inl (inside _ _)) (.inr rfl) r v mi t (.inl mi)⟩

theorem build (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A) (mix : NatPlus.Mixed M.toHeadData A)
    (chart : Chart C M.toHeadData n) (first : E) (bottom : ∀ e, first ≤ e)
    (slots : Slots M.toHeadData) (raw : E → Fibre M.toHeadData K S) (w : TableData C raw)
    (p : Ranking M.toHeadData) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∃ (grid : Five M.toHeadData (n+2)) (D : Tails (Num V) (Old V))
      (adm : D.admissible = Admissible M.toHeadData), D.shift = (PA.numbers A).plus ∧
      let P : Setup C M.toHeadData n K S := ⟨grid,chart,first,bottom,slots,raw,w,p,names,A,h,D,adm⟩
      ∃ g, P.run g ∧ Clean V grid.d g ∧ TableData C (P.actual (view V g)) ∧
        Def V (up {C.code} mark) (fun z => P.kept (view V g) z.2 z.1) := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  obtain ⟨grid,_⟩ := PacketTower.all M (num M.toHeadData 4)
  obtain ⟨D,adm,sh⟩ := old_tails names h mix
  let P : Setup C M.toHeadData n K S := ⟨grid,chart,first,bottom,slots,raw,w,p,names,A,h,D,adm⟩
  obtain ⟨g,v,c,_⟩ := execute M P
  exact ⟨grid,D,adm,sh,g,v,c,P.table g,P.flags g⟩

variable [LinearOrder S] [LinearOrder L] [LinearOrder J]

theorem noSeed (P : Setup C M.toHeadData n K S) (mix : NatPlus.Mixed M.toHeadData P.A)
    (shift : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) P.h
      P.D.shift = (PA.numbers P.A).plus) (m : Stamped C)
    (last : E) (top : ∀ e, e ≤ last) (closed : Table (Old V) Unit L J) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
    ∃ g, P.run g ∧ Clean V P.grid.d g ∧
    let W := view V g
    let T := P.actual W
    Traces M T P.p → P.Frozen W → (∀ e x y, P.p.rank x ≤ P.p.rank y → (T e).size x ≤ (T e).size y) →
    Cursors M.toHeadData T → (∀ r, (T last).member r → (T last).name r = ⊥) →
    ∃ β d, ∃ (c : Carrier T) (R : Register C c P.slots β),
      c.chosen = P.picked W ∧ R.kept = P.kept W ∧ Initial C c β P.D P.p d ∧
      Nonempty (FirstNames M.toHeadData C β) ∧
      ((∀ u t, u < t → (∀ g, g < t → g ≤ u) → Shift (T u) (T t) (β u)) →
      (∀ a, (∀ e, R.kept a e) → ∀ u e, u < e → (∀ g, g < e → g ≤ u) → Shift (T u) (T e) ↑a) →
      (∀ a, (∀ e, R.kept a e) → ∀ u e, u < e → (∀ g, g < e → g ≤ u) → ∀ r, c.chosen u r →
        (T u).name r = ↑a → β e ≤ (T e).name r → (T e).name r < ↑a →
        ∃ z, c.chosen e z ∧ (T e).name z = (T e).name r ∧
          (T e).key r < (T e).key z ∧ (T e).size r < (T e).size z) →
      ∃ q : ∀ a, (∀ e, R.kept a e) → Local C c β P.D P.p a,
        ClosedAtLimits M.toHeadData d → (∀ a k, ClosedAtLimits M.toHeadData (q a k).out) →
        R5WRead.Bodies R P.D closed P.first last →
        ¬ ∃ a v, Admissible M.toHeadData v ∧
          (∀ n, (T P.first).member (v n) ∧ (T P.first).name (v n) = a) ∧
          StrictAnti ((T P.first).key ∘ v)) := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) P.h
  obtain ⟨g,v,clean,_⟩ := execute M P
  refine ⟨g,v,clean,?_⟩
  intro W T s frozen size cuts spent
  have w := P.table g
  obtain ⟨β,d,⟨b⟩,_,_,least,init⟩ := R5WChoose.prepare P.names P.h w s P.D P.adm
  obtain ⟨c,chosen,R,kept⟩ := P.carrier (β := β) v least frozen
  have eq := chosen.trans (P.taken (β := β) v least)
  have ready := init _ c eq
  refine ⟨β,d,c,R,chosen,kept,ready,⟨b⟩,fun move change send => ?_⟩
  have data (a) (active : ∀ e, R.kept a e) : Nonempty (Local C c β P.D P.p a) :=
    retainedColumn P.names P.h w s size a (kept ▸ active) (change a active) P.D P.adm c eq (send a active)
  let q := fun a active => Classical.choice (data a active)
  refine ⟨q,fun endD endQ bodies => ?_⟩
  apply R5WRead.noSeed M P.names P.h mix m R cuts P.p b P.first last P.bottom top spent move closed
  intro F ad sh
  obtain rfl : F = P.D := same_tails (ad.trans P.adm.symm) (sh.trans shift.symm)
  exact ⟨⟨d,ready,endD⟩,fun a k => ⟨q a k,endQ a k⟩,bodies⟩

end R5WRegister
