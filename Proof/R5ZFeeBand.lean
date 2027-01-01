import R5ZFeePass
/-! (10.6) 真实组底以上分档。恰到 H 时仍可能有未满私价，须与严格越过 H 分开。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Z.Fee
open OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
open Failure
variable {A B : Table} {q d j r m t u : ℕ} {H h g : Addr}

theorem group_tip (p : LastPaid A r m H) (b : A g r u) (l : H.tip r 0 ≤ g) (v : g < H) :
    g = H.tip r g.deg ∧ g.deg < H.deg := by
  have s := (Table.size p.paid.1).trans (Table.lt p.paid.1)
  have w := Table.valid b
  have z : g.q = r := by
    have e := (Table.loc b).root
    exact e.eq_or_lt.resolve_right fun y => l.not_gt
      (Addr.lt_tip w ((Addr.size_eq (Table.pos b)).trans_le y) v 0)
  cases g with
  | sky => exact (Table.pos b rfl).elim
  | tip G i k =>
    change i = r at z
    subst i
    have x : G = H := le_antisymm (le_of_not_gt fun y => v.not_ge
      (Addr.lt_tip (Table.valid p.paid.1) s y k).le) (Addr.base_mono w.1 w.2.1 l)
    subst G
    exact ⟨rfl,(Addr.permits_iff (Table.pos p.paid.1)).mp w.2.2⟩

theorem top_same (p : LastPaid A r m H) (e : A H r u) (l : t < r) :
    ∀ g, A g t u ↔ A g t r := by
  intro g
  constructor
  · intro b
    by_contra n
    obtain ⟨i,h,_,j',k,w⟩ := Table.order e l b n
    exact w ((Table.branch e j' (p.high k)).mpr k)
  exact fun b => (Table.branch e l (p.high b)).mpr b

theorem top_end (p : LastPaid A r m H) (s : SlotMax A (r+1) r H) : LastPaid A (r+1) r H := by
  refine ⟨⟨s.bit,fun ⦃_⦄ b => Nat.lt_succ_iff.mp (Table.lt b)⟩,?_⟩
  intro i h b
  rcases (Nat.lt_succ_iff.mp (Table.lt b)).eq_or_lt with rfl|l
  · exact s.high b
  exact p.high ((top_same p s.bit l h).mp b)

/-- 同次无早转交时，末行就是紧后列本身在 r 的实付。 -/
theorem no_out (p : LastPaid A r m H) (s : SlotMax A (r+1) r g)
    (l : H.tip r 0 ≤ g) (_u : g < H)
    (e : OY.Trace (col A (r+1)) (r+1) (H ≤ ·) []) : LastPaid A (r+1) r g := by
  refine ⟨⟨s.bit,fun ⦃_⦄ b => Nat.lt_succ_iff.mp (Table.lt b)⟩,?_⟩
  intro i h b
  rcases (Nat.lt_succ_iff.mp (Table.lt b)).eq_or_lt with rfl|v
  · exact s.high b
  have hk : h < H := lt_of_not_ge fun w => (trace_empty e).mp rfl ⟨_,_,w,b⟩
  have k := (Table.size b).trans v
  exact (Addr.lt_tip (Table.valid b) k hk 0).le.trans l

theorem top_before (w : Forecast A B q d j) (p : Entry A q d j r m H)
    (s : SlotMax A (r+1) r H) (t : SlotMax A (r+1+d) (r+d) H) : r+1 < j := by
  have e := early_map (d:=d) p.left.paid.1 p.old
  have y := w.shift p.fromQ p.before s
  rw [e] at y
  have k := (Addr.tip_lt H r 0).le
  have v := p.before
  have f := w.turn p.fromQ p.before p.left.paid p.old p.bound s.bit k
    (t.same y (w.pre.restrict (by omega)).symm)
  apply w.early_equal p.fromQ p.before f
  intro g i h
  have z := h.trans_le p.fromQ
  exact (top_same p.left s.bit z g).trans ((w.early_eq p.before p.fromQ h).symm.trans
    (top_same p.right t.bit (by omega) g).symm)

/-- 没有转交时原表和移后表实际在相同档结束。在 H 本身还可有私段。 -/
inductive Band (A : Table) (H : Addr) (r : ℕ) : Addr → Prop where
  | mid {g : Addr} (s : SlotMax A (r+1) r g) (l : H.tip r 0 ≤ g) (v : g < H) : Band A H r g
  | top (s : SlotMax A (r+1) r H) : Band A H r H

namespace Band

theorem le (p : LastPaid A r m H) (b : Band A H r g) : g.deg ≤ H.deg := by
  cases b with
  | mid s l v => exact (group_tip p s.bit l v).2.le
  | top => exact le_rfl

theorem rise (p : Entry A q d j r m H) (b : Band A H r g)
    (b' : Band A H (r+d) h) (t : g.map (push q d) < h) : g.deg < h.deg := by
  have e := early_map (d:=d) p.left.paid.1 p.old
  cases b with
  | top =>
    rw [e] at t
    cases b' with
    | top => exact (lt_irrefl _ t).elim
    | mid _ _ v => exact (t.asymm v).elim
  | mid s l v =>
    obtain ⟨e',u⟩ := group_tip p.left s.bit l v
    cases b' with
    | top => exact u
    | mid a k y =>
      have f := (group_tip p.right a.bit k y).1
      conv at t => lhs; rw [e',Addr.map_tip,e,push_right p.fromQ]
      conv at t => rhs; rw [f]
      exact lt_of_not_ge fun z => z.eq_or_lt.elim (fun w => t.ne (by rw [w]))
        (fun w => t.asymm (Addr.tip_right _ _ w))

end Band
end R5Z.Fee
