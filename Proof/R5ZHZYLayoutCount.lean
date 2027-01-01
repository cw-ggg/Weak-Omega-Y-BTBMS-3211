import R5ZHZYLInput
/-! S 的个数由低槽起点给出。满额时，另从正规字总长度读出有限裸尾。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZHZYLayout
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WPrices R5ZHZYCover.Price
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A B C : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder A] [LinearOrder B] [LinearOrder C] {m b : ℕ}
  {D : R5WCode.Decoder 1} {P : R5WKeys.Parts H A B} {F : Alphabet A C} {Y : R5WChart.Rows H}
  (a : Audit R D P F Y) (s : Quota (R := R) (Y := Y) (F := F) (P := P) m b)

theorem count_eq (R : RawModel (Tests V)) (names : BareRun.Named H)
    (l : List (Num V)) (no : l.Nodup) (t : Num V) (mem : ∀ i, i ∈ l ↔ i < t) (n : ℕ) :
    l.length = n ↔ t = num H n := by
  have inj : Injective (num H) := fun _ _ e => (inc H).injective (congrArg (HeadClock.cast H) e)
  have nodup (k : ℕ) : ((List.range k).map (num H)).Nodup := List.nodup_range.map inj
  have seg (k : ℕ) (i : Num V) : i ∈ (List.range k).map (num H) ↔ i < num H k := by
    rw [List.mem_map,← R5WKeys.num_order names _ _ R.less]
    constructor
    · rintro ⟨j,h,rfl⟩; exact inc H (List.mem_range.mp h)
    intro h
    obtain ⟨j,e⟩ := R5WRegister.rows (H := H) (k := k) (u := i.val) (.inl h)
    obtain rfl : num H j.val = i := Subtype.ext e
    exact ⟨_,List.mem_range.mpr ((inc H).lt_iff_lt.mp h),rfl⟩
  have size : ((List.range n).map (num H)).length = n := by simp
  constructor
  · intro e
    apply le_antisymm
    · by_contra! h
      have w := ((nodup n).cons (fun g => ((seg n _).mp g).false)).length_le_of_subset
        (l₂ := l) (by
          intro i g
          rw [mem]
          rcases List.mem_cons.mp g with rfl|f
          · exact h
          exact ((seg n _).mp f).trans h)
      rw [List.length_cons,size,e] at w
      omega
    by_contra! h
    have w := (no.cons (fun g => ((mem t).mp g).false)).length_le_of_subset
      (l₂ := (List.range n).map (num H)) (by
        intro i g
        rw [seg]
        rcases List.mem_cons.mp g with rfl|f
        · exact h
        exact ((mem _).mp f).trans h)
    rw [List.length_cons,size,e] at w
    omega
  rintro rfl
  rw [← size]
  exact le_antisymm (no.length_le_of_subset fun i h => (seg _ _).mpr ((mem i).mp h))
    ((nodup _).length_le_of_subset fun i h => (mem _).mpr ((seg _ _).mp h))

theorem high_count (x : Y.Occ) (n : ℕ) : (shapes a s x).high.length = n ↔
    offset R D a.names a.test 0 x.val.1 (R.S x.val.2) = num H n := by
  refine count_eq R a.names _ (shapes a s x).once _ ?_ n
  intro i
  rw [(shapes a s x).exactHigh]
  exact Iff.trans (b := ↑(F.cap 1) ≤ a.full x i) ⟨fun h => h.ge,le_antisymm ((shapes a s x).bound i)⟩ ((a.split x).spec 1 i).symm

theorem tail_count (x : Y.Occ) (full : (shapes a s x).high.length = m) (r : Fin (b+1)) :
    (shapes a s x).endSize full = r ↔
    size R D H x.val.1 (R.S x.val.2) = num H (m+r.val) := by
  let u := shapes a s x
  obtain ⟨o,_,hit,_⟩ := (u.rest full).choose_spec
  have clean := u.once.append o (by
    intro i h e
    exact ((hit i).mp e).2.ne ((u.exactHigh i).mp h))
  have support (i : Num V) : i ∈ u.high ++ (u.rest full).choose ↔ i < size R D H x.val.1 (R.S x.val.2) := by
    rw [List.mem_append,u.exactHigh,hit]
    have h : a.full x i ≠ ⊥ ↔ i < size R D H x.val.1 (R.S x.val.2) := by
      rw [Audit.full,form];split <;> rename_i l <;> simp [l]
    rw [← h]
    exact ⟨fun t => t.elim (fun e => e.symm ▸ WithBot.coe_ne_bot) And.left,
      fun t => (u.bound i).eq_or_lt.imp id (fun e => ⟨t,e⟩)⟩
  rw [← count_eq R a.names _ clean _ support,List.length_append,show u.high.length = m from full,
    Nat.add_left_cancel_iff,Fin.ext_iff]
  rfl
end
end R5ZHZYLayout
