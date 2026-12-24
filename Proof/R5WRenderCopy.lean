import R5WRenderLog
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace R5WRender
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool R5WFreeze R5WChanges R5WKeys Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A B K : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder A] [LinearOrder B] [LinearOrder K]
variable {R} {x y : Old V} {a b p q i t : Num V}

theorem sameNumber (cp : Copy R H x y (originAt R H y))
    (m : SameNo R (originAt R H y) (originAt R H x) p q) :
    ink R H y p = ink R H x q ∧ (BoundAt R H y p → BoundAt R H x q) := by
  have e (a : O H) : remembered R H y p a ↔ remembered R H x q a := by
    rcases m.2 with ⟨h,rfl⟩|⟨h,g⟩
    · apply exists_congr
      intro j
      apply and_congr_right
      intro r
      exact cp _ ((R5WBlocks.next R).mp (r.trans_le h)) _
    have impossible (x : Old V) (v) (l : originAt R H x < v) : ¬ remembered R H x v a := by
      rintro ⟨j,rfl,z,f,load,t⟩
      rw [originAt,address_eq R load] at l
      exact (load.1 _ _ t).1.not_ge ((R5WBlocks.lt_next R).mp l)
    exact iff_of_false (impossible _ _ h) (impossible _ _ g)
  constructor
  · by_cases h : ∃ a, remembered R H y p a
    · obtain ⟨a,h⟩ := h
      rw [ink_eq R h,ink_eq R ((e _).mp h)]
    rw [ink,ink,dif_neg h,dif_neg (mt (exists_congr e).mpr h)]
  rintro (l|r)
  · exact .inl ((m.2.resolve_left fun h => l.not_ge h.1).2)
  exact .inr ((exists_congr e).mp r)

theorem twin_weight {d : TextOrder R H A} (cp : Copy R H x y (originAt R H y))
    (w : Twin R (originAt R H y) (originAt R H x) a b) : d.weight x b = d.weight y a := by
  rw [d.same]
  funext k
  rw [R5WKeys.text,R5WKeys.text,← w.1]
  split
  · rename_i l
    obtain ⟨u,v⟩ := w.2 k l
    unfold SameNo at v
    rw [glyph,glyph,u,← (sameNumber cp v).1]
    exact congrArg WithBot.some (congrArg (fun n => toLex (toLex (R.left (get R b k),n),ink R H y (R.right (get R a k)))) v.1.symm)
  rfl

theorem twin_valid (cp : Copy R H x y (originAt R H y)) (h : Clean R H y a)
    (w : Twin R (originAt R H y) (originAt R H x) a b) : Clean R H x b := by
  intro k l t
  rw [← w.1] at l
  obtain ⟨u,v⟩ := w.2 k l
  exact (sameNumber cp v).2 (h _ l (u.trans t))

theorem self_raised (R : RawModel (Tests V)) (i a : Num V) : Raised R i i a a := by
  have e (u) : SameNo R i i u u := ⟨rfl,(le_or_gt u i).imp (fun h => ⟨h,rfl⟩) (fun h => ⟨h,h⟩)⟩
  have t (v) : Twin R i i v v := ⟨rfl,fun _ _ => ⟨rfl,e _⟩⟩
  exact ⟨t _,rfl,fun _ _ => ⟨t _,rfl,fun _ _ => ⟨e _,t _⟩⟩⟩
end
end R5WRender
