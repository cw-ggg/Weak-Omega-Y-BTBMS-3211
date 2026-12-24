import R5WKeysProfile
import R5WPrices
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
open R5WBlocks (Walk node number_fn induction_num Occurs)
open R5KProgram OneY.PairPTO.ACA.Geo
variable {T : BitTest (good m)}
variable (cert : Certified D₀ T) (test : ∀ n, Profile R (d n))
include a h run src pool test in
theorem all_logged (mem : Live S g x) (load : Load R H x z f) (lt : i < lengthAt R H x) :
    R5WPrices.Logged R H x (R5WPrices.val R (R5WPrices.col R H x) i) := by
  obtain ⟨uz,n,s,ls,att⟩ := layer_of a h run src pool mem load
  have lt' : phys R z < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ uz
  have row := (((src.inspect n).layer ls).2 _ lt' (base_le R _ _)).1
  have atZ : get R s (phys R z) = head R z := att.2.2 _ uz
  have simple := (src.simple n).simple ls lt'
  obtain ⟨j,jl,e⟩ := ls
  have v := test n j jl
  simp only [e,R.left_pair,R.right_pair] at v
  rw [lengthAt,address_eq R load] at lt
  have q := v _ lt' (base_le R _ _).not_gt i (by rw [atZ];exact lt)
  rw [atZ] at q
  rw [R5WPrices.Logged,R5WPrices.val,R5WPrices.col,address_eq R load]
  intro k l
  unfold R5WPrices.TokenOK
  rcases q _ l with ⟨tag,hi|⟨p,w,r,b⟩⟩|⟨tag,r⟩
  · rw [if_pos tag,R5WPrices.baseAt,address_eq R load];exact .inl hi
  · rw [if_pos tag]
    obtain ⟨b,c⟩ := lower_log a h run src pool mem load att.2.2 simple row.2.1 w b
    exact .inr ⟨b,p,r,c⟩
  rw [if_neg tag];exact r

include a h run src pool cert test in
theorem old_price (mem : Live S g x) : R5WPrices.Physical R D₀ H x := by
  obtain ⟨z,f,load⟩ := R5WTerminal.loaded a h mem
  obtain ⟨_,q⟩ := physical_row a h run src pool cert mem load
  refine ⟨(book a h run mem load).strict,fun _ => all_logged a h run src pool test mem load,?_⟩
  rw [lengthAt,R5WPrices.col,R5WPrices.baseAt,address_eq R load]
  exact fun i l => (q i l).1.2.2.2.2.1

variable {ord : TextOrder R H A} (s : R5WPrices.Sound R D₀) (c : Complete R ord p)
include a h run src pool cert test s c in
theorem live_valid (bound : ∀ x, L.len x ≤ lengthAt R H x) : Valid R L p (S.actual (view V g)) := by
  apply valid_live a h run src pool cert bound
  intro r mem
  have ph := old_price a h run src pool cert test mem
  exact R5WPrices.read s c ph.ordered ph.logged

open R5WHistory (Extra Verified)

abbrev paidChecks (D : R5WCode.Decoder m) (Q : Extra m := R5WSiblings.unitCheck m) :=
  R5WPrices.checks D ((profile m).and Q)

theorem paidJoint (cert : Certified D₀ T) (l : D₀.Linear) (Q : Extra m := R5WSiblings.unitCheck m) :
    ∃ E : R5WCode.Decoder m, Certified E T ∧ E.Linear ∧ Verified E (paidChecks E Q) ∧
      E.output = D₀.output ∧ E.audit = D₀.audit ∧ E.compare = D₀.compare ∧
      ∀ k, D₀.SafeWords k → E.SafeWords k := R5WPrices.joint cert l ((profile m).and Q)
end
end R5WKeys
