import R5ZCantorOccupancy
/-! The two concrete scans allocate exactly the same indices on the target side. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Cantor.Named
open R5Z.ChargeLabel (Layer Valid budget oldLeaves)
variable {H J α β : Type} [LinearOrder H] [LinearOrder J] [LinearOrder α] [LinearOrder β]
variable {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
variable {w : Books H α} {v : Books J β} {us : List Layer} {ts : List (Named H α)}
variable {rs : List (Named J β)} {n m : ℕ} {xs : List α}

namespace Indexed
variable (k : Indexed C N w ts us)
include k

theorem exact_books (p : C.Ready N) (b : ∀ t ∈ ts, height t ≤ n) : books C n ts = w := by
  have a := covers p (show Input N n ts from ⟨b,k.native⟩)
  have x : (books C n ts).high = w.high :=
    a.high_order.eq_of_mem_iff k.high_order (fun h => (a.high h).trans (k.high h).symm)
  have y : (books C n ts).old = w.old := a.old.trans k.old.symm
  cases w
  exact congrArg₂ Books.mk x y

theorem exact_indices (p : C.Ready N) (b : ∀ t ∈ ts, height t ≤ n) :
    indexAll C n ts = some us := by
  rw [indexAll,k.exact_books p b]
  apply Table.map_iff.mpr
  obtain ⟨l,t⟩ := List.forall₂_iff_get.mp k.paired
  exact List.forall₂_iff_get.mpr ⟨l,fun i a c => (t i a c).exec (b _ (List.getElem_mem a))⟩

theorem realize (p : C.Correct N) (q : D.Correct M) (r : Replacement N M w v) :
    ∃ rs, Indexed D M v rs us := by
  obtain ⟨rs,g⟩ := all_replace p q r k.all
  refine ⟨rs,rebuild_index q r.newOld r.newHigh g ?_ ?_⟩
  · intro i h;exact (k.highs i).mpr (r.counts.symm ▸ h)
  intro i h; exact (k.lows p i).mpr (r.sizes.symm ▸ h)

theorem admissible (p : C.Correct N) (o : RawOrder N) (b : ∀ t ∈ ts, height t ≤ n)
    (f : Codec.Fits w.old.length m us) : Admissible N n ts := by
  refine ⟨⟨b,k.native⟩,?_⟩
  intro t l
  obtain ⟨u,h,r⟩ := Table.memberLeft k.all l
  have z : BookOrder C N w := ⟨p,o,k.valid,k.high_order⟩
  exact (z.ordered r).mpr (f u h).1

theorem promote_eq (p : C.Ready N) (b : ∀ t ∈ ts, height t ≤ n)
    (enough : ∀ u ∈ us, budget u ≤ m) :
    promote C n ts = C.writeLayers w.old.length m us := by
  rw [promote,k.exact_indices p b,Option.bind_some,k.exact_books p b]
  apply Table.map_same
  intro u h
  rw [Codec.writeLayer,Codec.writeLayer,ChargeLabel.write_exact (enough u h),
    ChargeLabel.write_exact (k.budget_bound p.toCorrect b u h)]

end Indexed
end R5Z.Cantor.Named
