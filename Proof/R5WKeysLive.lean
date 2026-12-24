import R5WKeys
import R5WTerminalSupport
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WKeys
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool R5WFreeze R5WChanges Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder A] [LinearOrder B]
open R5WChart (Event Scan)
variable {K : Type} [LinearOrder K] {n : ℕ} {P : R5WChart.Source H n X}
  {D : Five H (n+2)} {L : Scan P D} {C : Events V (Event P)} {S : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {adm : Admissible H u}
  {k : Keys V K} {p : Parts H A B} {x y : Old V} {i j : Num V}
open R5WHistory (Parent)
variable {m : ℕ} {D₀ : R5WCode.Decoder m} {g : U} {z : Num V}
open R5WTerminal (Has prior readLive rooted)
open R5WHistory (Prior Listed Attached once Simple Correct)
variable {R} {f y₀ : Old V} {w p₀ q : Num V} {d : Num V → Num V}
  (a : Matches R names adm L k S) (h : R5WFreeze.Physical R L) (run : S.run g)
  (src : Source R D₀ d) (pool : ∀ i, R5WBlocks.member H R d (u i))
include a h run src pool

theorem lower_log (mem : Live S g x) (load : Load R H x z f) {s : Num V}
    (line : ∀ j, j < len R (word R z) → get R s (R5WInternal.add R (R5WBranches.base R z) j) = get R (word R z) j)
    (simple : Simple R s (phys R z)) (ok : Correct R (once R s (phys R z)) (phys R z))
    (lt : i < phys R z) (v : Prior R s (phys R z) (phys R z) i) : Has R H x i := by
  exact R5WTerminal.prior a h run src pool mem load line simple ok lt le_rfl v

theorem live_logged (mem : Live S g x) (load : Load R H x z f) (lo : start R z ≤ i)
    (hi : i < len R (head R z)) : ∃ p b, Parent R (head R z) i p ∧ Slot R H x p b := by
  obtain ⟨uz,n,s,ls,att⟩ := layer_of a h run src pool mem load
  have lt : phys R z < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ uz
  have row := (((src.inspect n).layer ls).2 _ lt (base_le R _ _)).1
  have atZ : get R s (phys R z) = head R z := att.2.2 _ uz
  obtain ⟨p,l,w,_,_,reg,_⟩ := row.2.2 i (by rw [atZ];exact hi)
  rw [atZ] at w reg
  have old : Prior R s (phys R z) (phys R z) p := by
    apply reg
    by_cases t : R.right (get R (head R z) R.zero) = R.zero
    · rw [R5WFreeze.start,if_pos t] at lo;exact .inl ((R5WBlocks.next R).mp lo)
    exact .inr t
  obtain ⟨b,e⟩ := lower_log a h run src pool mem load att.2.2 ((src.simple n).simple ls lt) row.2.1 l old
  exact ⟨p,b,w,e⟩
end
end R5WKeys
