import R5ZFrontFresh
import R5ZFrontProtect
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZFrontPrepare
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry
open R5ZStableCrownBT R5ZStableManyBT R5ZStableProtectBT
open R5ZFrontProtect (AtVisits Remaining)
open R5ZFrontBTReturn (Prepared Layout FlatFee TreeB)
open R5ZStableBT (decodeHead)
variable {A B P R S T U V : Stack} {b c : Column} {x z n : ℕ} {D E F G H J K W : Forest}
  {L : List Patch} {v : Bool} {ts : List TreeB}

/-- 一条成功先序足以控制所有可达前缀，包括发生扩张的访问。 -/
theorem residual (pre : Pre ReadGuard A R U) (tr : ScanTo A R B T) :
    ∃ P V, B = A ++ P ∧ U = P ++ V ∧ Pre ReadGuard B T V := by
  induction tr with
  | start => exact ⟨[],U,by simp,by simp,pre⟩
  | @pass B T c _ off ih =>
    obtain ⟨P,V,rfl,rfl,h⟩ := ih
    cases h with
    | cons r _ g =>
      obtain rfl := read_single r (.inl ⟨off,rfl⟩)
      exact ⟨P ++ [c],_,by simp,by simp,g⟩
  | @apply B T c L F _ pub run lay ih =>
    obtain ⟨P,V,rfl,rfl,h⟩ := ih
    cases h with
    | cons r _ g =>
      obtain rfl := read_single r (.inr ⟨pub,_,F,⟨L,run,rfl⟩,lay,rfl⟩)
      exact ⟨P ++ [c],_,by simp,by simp,g⟩

theorem bounded (pre : Pre ReadGuard A R U) : Bounded A R := by
  refine ⟨A.length+U.length,?_⟩
  intro B T tr
  obtain ⟨P,V,rfl,rfl,_⟩ := residual pre tr
  simp only [List.length_append]
  omega

/-- 只核对先序扫描遇到的成功日志。 -/
inductive Inspected : Stack → Stack → Prop where
  | nil {A : Stack} : Inspected A []
  | skip {A R : Stack} {c : Column} : ¬ Public (A ++ [c]) A.length →
      Inspected (A ++ [c]) R → Inspected A (c::R)
  | step {A R : Stack} {c : Column} {L : List Patch} {F : Forest} :
      Public (A ++ [c]) A.length →
      execute A c (PhysBT.body A.length R) = some L →
      R = (PhysBT.body A.length R).cols ++ (shift (A.length+1) (PhysBT.body A.length R).cols.length F).cols →
      SurfaceRows A c (PhysBT.body A.length R) → Remaining A c (PhysBT.body A.length R) L →
      Inspected (A ++ [c]) ((finalBody A.length (PhysBT.body A.length R) L).cols ++
        (shift (A.length+1) (finalBody A.length (PhysBT.body A.length R) L).cols.length F).cols) →
      Inspected A (c::R)

theorem Inspected.advance (a : Inspected A (c::R)) (r : ReadGuard A c R T) :
    Inspected (A ++ [c]) T := by
  cases a with
  | skip off t =>
    obtain rfl := read_single r (.inl ⟨off,rfl⟩)
    exact t
  | @step _ _ _ L F pub e lay _ _ t =>
    obtain rfl := read_single r (.inr ⟨pub,_,F,⟨L,e,rfl⟩,lay,rfl⟩)
    exact t

theorem Inspected.remaining (a : Inspected A R) (tr : ScanTo A R B T) : Inspected B T := by
  induction tr with
  | start => exact a
  | pass _ off ih => exact ih.advance (.inl ⟨off,rfl⟩)
  | @apply B T c L F _ pub e lay ih => exact ih.advance (.inr ⟨pub,_,F,⟨L,e,rfl⟩,lay,rfl⟩)

def QuietSlots (A U : Stack) := ∀ P c T, U = P ++ c::T → ∀ e ∈ c, NoKeys (A ++ P ++ [c]) e.2.cols

theorem Inspected.atVisits (a : Inspected A R) (pre : Pre ReadGuard A R U) (s : QuietSlots A U) :
    AtVisits A R := by
  intro B c T tr
  obtain ⟨P,V,rfl,rfl,h⟩ := residual pre tr
  cases h
  refine ⟨s P _ _ rfl,?_⟩
  cases a.remaining tr with
  | skip off _ => exact fun p => (off p).elim
  | step _ e _ surf rem _ =>
    refine fun _ => ⟨surf,?_⟩
    intro L v
    obtain rfl := Option.some.inj (v.symm.trans e)
    exact rem

theorem visits (pre : Pre ReadGuard [[]] R U) (rows : RowsOK [[]] (forest R))
    (a : Inspected [[]] R) (s : QuietSlots [[]] U) : Visits R :=
  ⟨R5ZFrontProtect.visits rows (a.atVisits pre s),bounded pre⟩
end R5ZFrontPrepare
