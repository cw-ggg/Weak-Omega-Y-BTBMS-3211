import R5ZPhysAhead

/-! 直接根以前先停，随后按同一门动态扫描所有横列及内价。 -/
set_option autoImplicit false
namespace R5Z.Phys.Protect
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT R5Z.Guard
variable {g : Port} {m : Scope} {P R : List Key} {k : Key}
    {Y Z : Fees Forest} {a : Token Forest} {L T : Ledger}

/-- 直接高段内的第一付款段高于 s。在该域，`Later` 就是该段不以 s 开头。 -/
theorem high_iff (h : m.good g.x) (t : tokens (bill g.x g.s) < tokens (priceRow m.z (unpack Y))) :
    Later (tokens (receipt g m g.s)) Y ↔ ¬ bill g.x g.s <+: priceRow m.z (unpack Y) := by
  have eq := receipt_row h (List.prefix_refl _)
  have r : tokens (unpack Y) = Y := by simp [tokens,unpack,Function.comp_def]
  have gt : tokens (receipt g m g.s) < Y := by
    rw [← r,← price_lt m.z,eq];exact t
  rw [Later,and_iff_right gt]
  apply not_congr
  constructor
  · rintro ⟨T,u⟩
    have w : receipt g m g.s ++ unpack T = unpack Y := by
      apply tokens_inj
      simpa [unpack,tokens,Function.comp_def] using u
    exact ⟨priceRow m.z (unpack T),by rw [← eq,← w];exact (List.map_append).symm⟩
  rintro ⟨T,u⟩
  refine ⟨tokens (rebuild m.z T),?_⟩
  rw [← tokens_append,receipt,← show rebuild m.z (bill g.x g.s ++ T) = rebuild m.z (bill g.x g.s) ++ rebuild m.z T from List.map_append,
    u,rebuild_relative,r]

noncomputable section
open Classical

def ahead (g : Port) (m : Scope) (Y : Fees Forest) := Later (tokens (receipt g m g.s)) Y

def trim (g : Port) (m : Scope) (L : Ledger) :=
  L.foldr (fun Y (k : Scope → Ledger) v => if ahead g v Y then Y :: k (advance g v Y) else [])
    (fun _ => []) m

theorem trim_cons (g : Port) (m : Scope) (Y : Fees Forest) (L : Ledger) :
    trim g m (Y::L) = if ahead g m Y then Y :: trim g (advance g m Y) L else [] := rfl

theorem trim_le (g : Port) (m : Scope) (L : Ledger) : trim g m L ≤ L := by
  induction L generalizing m with
  | nil => exact le_rfl
  | cons Y L ih =>
    rw [trim_cons];split
    · exact List.cons_le_cons _ (ih _)
    exact nil_le_list _

theorem trim_mono (g : Port) (m : Scope) : Monotone (trim g m) := by
  intro L T le
  induction L generalizing m T with
  | nil => exact nil_le_list _
  | cons Y L ih =>
    rw [trim_cons];split
    · next u =>
      cases T with
      | nil => exact ((List.nil_lt_cons _ _).not_ge le).elim
      | cons Z T =>
        have b := OY.consLe.mp le
        have v : ahead g m Z := Later.up u (b.elim le_of_lt (fun e => e.1.le))
        rw [trim_cons,if_pos v]
        apply OY.consLe.mpr
        rcases b with k|⟨rfl,k⟩
        · exact .inl k
        exact .inr ⟨rfl,ih _ k⟩
    exact nil_le_list _

def firstPass (g : Port) (n : ℕ) (m : Scope) :=
  Series.scan (fun v => line g v (protect g n v.inner)) (advance g) m

def clipped (g : Port) (n : ℕ) (m : Scope) (L : Ledger) :=
  finish (firstPass g n m).cut (trim g m L)

theorem clipped_before (n : ℕ) (h : m.good g.x) (L : Ledger) :
    trim g m (clipped g n m L) = clipped g n m L := by
  let f := fun v : Scope => line g v (protect g n v.inner)
  change trim _ _ (finish (Series.run f (advance g) m) (trim g m L)) = _
  change _ = finish (Series.run f (advance g) m) (trim g m L)
  induction L generalizing m with
  | nil => rfl
  | cons Y L ih =>
    rw [trim_cons];split
    · next u =>
      cases e : (f m).cut Y with
      | none => rw [Series.skip f _ e,trim_cons,if_pos u,ih (advance_good h Y)]
      | some Z =>
        have k : ahead g m Z := by
          rw [← (f m).stop e];exact line_high n h u
        rw [Series.take f _ e,trim_cons,if_pos k];rfl
    rfl

theorem clipped_fixed (n : ℕ) (h : m.good g.x) (L : Ledger) :
    clipped g n m (clipped g n m L) = clipped g n m L := by
  rw [clipped,clipped_before n h]
  exact (firstPass g n m).idempotent _

theorem clipped_le (g : Port) (n : ℕ) (m : Scope) (L : Ledger) : clipped g n m L ≤ L :=
  ((firstPass g n m).lower _).trans (trim_le _ _ _)

theorem clipped_mono (g : Port) (n : ℕ) (m : Scope) : Monotone (clipped g n m) :=
  (firstPass g n m).mono.comp (trim_mono g m)

end
end R5Z.Phys.Protect
