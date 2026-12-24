import R5WArrivalsSheet
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WArrivals
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)} {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {g : U}
  {P : Setup C M.toHeadData n K S} {e : E}
open R5WChart R5WLimits
variable {Q : Source M.toHeadData n X} {D : Five M.toHeadData (n+2)}
  {T : Setup (events Q D) M.toHeadData n K S}

theorem beforeMiddle (run : T.run g) (f : T.Frozen (view V g))
    (stock : Test M.toHeadData {old} (T.raw T.first).member)
    (q : ∀ u, u < middle Q → Inputs M T u) (t : Event Q) (h : t < middle Q) : SeenAt T g t := by
  refine through run (stamped Q D) f stock t (fun u l => q u (l.trans_lt h)) ?_
  intro u l ne many _
  have a := l.trans_lt h
  rcases limit_cases T.h u ne many with rfl|⟨x,rfl⟩|rfl
  · exact a.false.elim
  all_goals exact (a.not_ge (by_row _ (by simp [row,middle,paid,R5WChart.last,R5WChart.single,site])).le).elim

theorem emptyAt (run : T.run g) (f : T.Frozen (view V g))
    (stock : Test M.toHeadData {old} (T.raw T.first).member)
    (q : ∀ u, u < middle Q → Inputs M T u) (i) (h : Longer M.toHeadData i) :
    PairAt T g (empty Q i h false) (empty Q i h true) := by
  have lt (b) : empty Q i h b < middle Q := by_row _ (by simp [row,middle,R5WChart.empty,R5WChart.single,site])
  exact fun a _ b _ => incoming (q _ (lt false)) (q _ (lt true))
    (beforeMiddle run f stock q _ (lt false)) a b

/-- No limit after the threshold is required, nor the final cut. -/
def PriorLimits (T : Setup (events Q D) M.toHeadData n K S) (g : U) (x : X) :=
  ∀ t, t ≤ paid Q x false → (t = middle Q ∨ ∃ y, t = paid Q y false) → LimitAt T g t

theorem paidAt (run : T.run g) (f : T.Frozen (view V g))
    (stock : Test M.toHeadData {old} (T.raw T.first).member)
    (q : ∀ u, Inputs M T u) (x : X) (lim : PriorLimits T g x) :
    ∀ a b, Window b (Incoming T g (paid Q x false) (paid Q x true) a) := by
  refine incoming (q _) (q _) (through run (stamped Q D) f stock _ (fun u _ => q u) ?_)
  intro u l ne many w
  refine lim _ l ?_ ne many w
  rcases limit_cases T.h u ne many with rfl|p|rfl
  · exact .inl rfl
  · exact .inr p
  exact (l.not_gt (by_row _ (by simp [row,paid,R5WChart.last,R5WChart.single,site]))).elim

/-- A simultaneous old graph of all sampled merge bits suffices. -/
theorem sample (run : P.run g) {t : E} (p : Num V → Set.Iio t) (cof : Cofinal M.toHeadData p)
    (read : OnSquares M (fun x y => ∃ i, OldInduction.old M.toHeadData i = x ∧
      view V g (P.tick (p i).val (R5WClock.merge M.toHeadData)) y)) : LimitAt P g t := by
  intro ne _ _ b
  let H := M.toHeadData
  letI := numOrder H
  obtain ⟨z,h⟩ := Image.double H.model b (NatPlus.wObj H)
  obtain ⟨u,l⟩ := PairLex.unionSet H.model z
  obtain ⟨r,c⟩ := read.restrict u
  obtain ⟨s,v⟩ := eventual_set H b r
  refine ⟨s,fun y m => ?_⟩
  have atR (i) : At H r i y ↔ P.picked (view V g) (p i).val y := by
    have left := (l _).mpr ⟨_,(h _).mpr (.inr rfl),NatPlus.mem H i⟩
    have right := (l _).mpr ⟨_,(h _).mpr (.inl rfl),m⟩
    rw [At,c,and_iff_right left,and_iff_right right,← P.merge_eq run]
    exact ⟨fun ⟨j,ej,w⟩ => (OldInduction.old_inj H ej) ▸ w,fun w => ⟨i,rfl,w⟩⟩
  rw [v y m,P.inter run t ne]
  constructor
  · rintro ⟨j,k⟩ e l
    obtain ⟨i,d⟩ := cof e l
    exact prior_pick M P run (d (max j i) (le_max_right ..)) _ ((atR _).mp (k _ (le_max_left ..)))
  exact fun h => ⟨P.A.zero,fun i _ => (atR _).mpr (h _ (p i).property)⟩
end R5WArrivals
