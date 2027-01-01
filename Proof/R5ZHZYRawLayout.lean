import R5ZHZYRawData
import R5ZHZYLayoutChart
/-! 沿用 Core.Grid.schedule 的压缩，但须保留旧名等式，不能只取 Nonempty 的选择。 -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5ZHZYRaw
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5ZHZYCore
open OneY.PairPTO.ACA Second Bare.Endpoint R5WDescent
open R5ZHZYScan R5ZHZYScan.Times R5WClock
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k b : ℕ}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} {d : Num V → Num V}
  {u : Num V → Old V} (X : Input H R d u (k+1) b)
  (G : R5ZHZYLayout.Grid H (k+2)) (eq : ∀ e : X.E, X.layout.events.code e = G.stamp e.val)

include eq in
theorem named : ∃ D : Clock X, BareNames D ∧ PaidNames D := by
  let J : R5ZHZYCore.Grid H X.layout.events (before X.code 0) k := {
    point := fun i q => G.atPos (toLex (i,q))
    order := fun _ _ _ _ => G.lt _ _
    test := G.test
    inside := by
      intro e
      rw [eq]
      unfold before R5ZHZYLayout.Grid.stamp
      generalize ofLex e.val = t
      cases t with
      | inl p => exact iff_of_true trivial ⟨_,_,congrArg G.atPos (toLex_ofLex _)⟩
      | inr i =>
        refine iff_of_false (Nat.not_lt_zero _) ?_
        rintro ⟨j,q,e⟩
        have l := G.above (toLex (j,q)) i.val
        rw [e] at l
        exact Canonical.irreflexive H _ l }
  let L := before X.code 0
  let C := X.layout.events
  have all (e : X.E) : ∃ i x, L e → J.point i x = C.code e := by
    by_cases l : L e
    · obtain ⟨i,x,h⟩ := (J.inside e).mp l
      exact ⟨_,_,fun _ => h⟩
    exact ⟨0,zero H,fun h => (l h).elim⟩
  choose j q w using all
  have r (e i x) : J.point i x = C.code e ↔ L e ∧ j e = i ∧ q e = x := by
    constructor
    · intro h
      have l := (J.inside e).mpr ⟨_,_,h⟩
      exact ⟨l,J.inj ((w e l).trans h.symm)⟩
    rintro ⟨l,rfl,rfl⟩
    exact w e l
  let A : Schedule H C L (k+2) := {
    block := j, tick := q
    lt := fun t e l m h => (J.order ..).mp (by rw [w t l,w e m];exact (X.layout.stamp _ _).mpr h)
    read := fun i e x u v => (J.test i x _ v u).congr fun y => r (e y) _ _ }
  have low (e : X.E) (a : L e) (z : j e = 0) : q e < gap H := by
    have l : e < middle X.code := by
      apply (X.layout.stamp _ _).mp
      rw [← (r e 0 _).mpr ⟨a,z,rfl⟩,eq]
      exact (J.order 0 (Fin.succ 0) (q e) (zero H)).mpr (Prod.Lex.left _ _ (Fin.succ_pos _))
    rcases cases_cut X.code e with rfl|⟨i,h,s,rfl⟩|rfl|⟨x,s,rfl⟩|rfl
    · rw [(r _ 0 (zero H) |>.mp (eq (first X.code)).symm).2.2]
      exact (zero_le H _).trans_lt (lt_next H _)
    · rw [(r _ 0 (stamp (HeadClock.cast H i) s) |>.mp (eq (bare X.code i h s)).symm).2.2]
      exact R5WClock.next_strict H (side_lt (.inl (num_lt_omega H i)))
    · exact l.false.elim
    · exact (l.asymm (low_paid ..)).elim
    exact (l.asymm (ml _)).elim
  let D := compress A (gap H) low
  have name (e i x) (h : J.point i x = C.code e) : D.name e =
      R5ZHZYCore.address (col i) (move (gap H) i x) := by
    obtain ⟨_,rfl,rfl⟩ := (r e i x).mp h
    rfl
  refine ⟨D,fun i h s => name _ 0 (stamp (HeadClock.cast H i) s) (eq (bare X.code i h s)).symm,?_⟩
  intro x i y t l
  refine name _ i.succ (stamp y l) ?_
  rw [show C.code _ = _ from eq (paid X.code x l)]
  change J.point _ _ = G.stamp (R5ZHZYScan.bill (X.code x) l)
  rw [t]
  rfl

include eq in
theorem blank (ev : Local.Eval H {Local.old} mark X.p.code) (no : ∀ _ : X.Y.Occ, False) :
    ∃ D : Clock X, ∃ z, RawData D z := by
  obtain ⟨D,h,_⟩ := named X G eq
  exact ⟨D,empty ev h no⟩

include eq in
theorem full (ev : Local.Eval H {Local.old} mark X.p.code) (p : Priced X) :
    ∃ D : Clock X, ∃ z, RawData D z := by
  obtain ⟨D,h,t⟩ := named X G eq
  exact ⟨D,actual ev p h t⟩
end
end R5ZHZYRaw
