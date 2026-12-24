import R5WKeysRoot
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
variable {m : ℕ} {D : R5WCode.Decoder m} {x y : Old V} {z v i j w : Num V}

open R5WBlocks (roots start_in convex shift_strict)

theorem at_zero (h : col R z < len R (word R z)) : R5WPool.present R (loc R z) R.zero := by
  have e : R5WInternal.add R (col R z) R.zero = col R z := PA.Arithmetic.add_zero _ _
  refine ⟨e.trans_lt h,?_⟩
  by_cases p : roots.sees R (word R z) (col R z)
  · left;refine ⟨p,?_⟩
    rw [R5WBlocks.active,R5WPool.raw,R.left_pair,R.right_pair]
    rw [show R5WInternal.add R (R.right (loc R z)) R.zero = col R z from e]
    exact start_in R h p rfl
  exact .inr ⟨p,fun _ l g => (g.not_ge (((R5WBlocks.lt_next R).mp l).trans_eq e)).elim⟩

theorem at_earlier (h : col R z < len R (word R z)) (p : R5WPool.present R (loc R z) i) (l : j < i) :
    R5WPool.present R (loc R z) j := by
  have k := shift_strict R (col R z) l
  refine ⟨k.trans p.1,?_⟩
  rcases p.2 with ⟨u,v⟩|⟨u,v⟩
  · left;refine ⟨u,?_⟩
    rw [R5WBlocks.active,R5WPool.raw,R.left_pair,R.right_pair] at v ⊢
    exact convex R (start_in R h u rfl) v (base_le R _ _) k.le
  exact .inr ⟨u,fun t a => v t ((R5WBlocks.lt_next R).mpr (((R5WBlocks.lt_next R).mp a).trans k.le))⟩

variable {R} (s : Sound R D) (a : Origin R H x z) (b : Origin R H y v)
  {d : TextOrder R H A} {p : Parts H A B} (c : Complete R d p)

include s a in
theorem body_paint (l : R.zero < i) :
    Paint R (phys R (address R H x)) (sheet R (address R H x) i)
      (column R (R5WMixed.value R (loc R z) i)) := by
  rw [a.eq,R5WMixed.value,if_neg (fun q => l.ne' q.1)]
  exact (s _ _).2.1.1

include s a b c in
theorem mixed {K : Type} [LinearOrder K] {k : Keys V K} (r : Reads R p k)
    (l : R5WMixed.Before R D (loc R z) (loc R v)) : k.value x (start R z) < k.value y (start R v) := by
  obtain ⟨t,_,u,pre,lt⟩ := l
  apply (r.compare ..).mpr
  rcases (R5WBlocks.zero_le R t).eq_or_lt with rfl|h
  · exact .inl (root_less s a b c (lt.resolve_left (not_not.mpr (at_zero R a.real))))
  refine .inr ⟨root_equal s a b c (pre _ h (at_zero R b.real)).2,(c.below ..).mpr ?_⟩
  refine ⟨t,fun i e => ?_,?_⟩
  · rw [bodyRow,bodyRow]
    by_cases q : R.zero < i
    · have y := at_earlier R b.real u e
      obtain ⟨x,l⟩ := pre _ e y
      rw [if_pos (show has R _ _ by rw [a.eq];exact ⟨q,x⟩),if_pos (show has R _ _ by rw [b.eq];exact ⟨q,y⟩)]
      exact congrArg WithBot.some (weight_equal a.ink b.ink (body_paint s a q) (body_paint s b q) (congrArg (column R) l))
    rw [if_neg (fun n => q n.1),if_neg (fun n => q n.1)]
  rw [bodyRow,bodyRow,if_pos (show has R (address R H y) t by rw [b.eq];exact ⟨h,u⟩)]
  split
  · rename_i hit
    rw [a.eq] at hit
    have f := lt.resolve_left (not_not.mpr hit.2)
    exact WithBot.coe_lt_coe.mpr (weight_less a.ink b.ink (body_paint s a h) (body_paint s b h) ((s _ _).1.2 f))
  exact WithBot.bot_lt_coe _
end
end R5WKeys
