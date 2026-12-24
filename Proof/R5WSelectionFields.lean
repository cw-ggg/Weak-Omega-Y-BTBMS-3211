import R5WSelectionTransfer

/-! 相邻物理条件和末切身体只读实际成员。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WSelection
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U E K S L J : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {n : ℕ}
  {P : Setup C H n K S} {g : U} {T : E → Fibre H K S}

structure Remaining [LinearOrder S] [LinearOrder L] [LinearOrder J]
    (P : Setup C H n K S) (g : U) (last : E) (Z : Table (Old V) Unit L J) : Prop where
  move : letI := numOrder H
    letI := numBot (H := H) P.h
    let T := P.actual (view V g)
    ∀ u e, Adjacent u e → ∀ b, (T u).leastBad P.D b → Change (T u) (T e) b
  change : let T := P.actual (view V g)
    ∀ a, P.kept (view V g) a last → ∀ u e, Adjacent u e → Change (T u) (T e) ↑a
  send : letI := numOrder H
    letI := numBot (H := H) P.h
    let W := view V g
    let T := P.actual W
    ∀ a, P.kept W a last → ∀ u e, Adjacent u e → ∀ x, P.picked W u x →
      (T u).name x = ↑a → (∃ b, (T e).leastBad P.D b ∧ b ≤ (T e).name x) → (T e).name x < ↑a →
      ∃ z, P.picked W e z ∧ (T e).name z = (T e).name x ∧
        (T e).key x < (T e).key z ∧ (T e).size x < (T e).size z
  body : letI := numOrder H
    letI := numBot (H := H) P.h
    let T := P.actual (view V g)
    ∀ a r, P.kept (view V g) a last → Issued H a r →
      Nonempty (R5WRead.Body P.D (T P.first) (T last) Z P.slots a (Mother H r))

namespace Covers
variable (w : Covers P g T) (d : TableData C T) (r : P.run g)
  {u e : E} {a : Label H}
local notation "Q₁" => refill P T d
local notation "X₀" => P.actual (view V g)
local notation "X₁" => Setup.actual Q₁ (view V g)
include w

theorem least (u : E) (a : Label H) :
    letI := numOrder H
    letI := numBot (H := H) P.h
    (X₀ u).leastBad P.D a ↔ (X₁ u).leastBad P.D a := by
  unfold Table.leastBad
  simp only [(w.actual d u).bad P]

theorem first_actual : X₀ P.first = X₁ P.first := by
  unfold Setup.actual
  rw [P.base_first,show P.first = (Q₁).first from rfl,(Q₁).base_first]
  simp only [refill,w.first]
  rfl

include r in
theorem shift (l : Adjacent u e) (h : Change (X₀ u) (X₀ e) a) : Change (X₁ u) (X₁ e) a := by
  have m (x) := ((w.actual d e).mem x).mpr
  have b (x) (p : (X₁ e).member x) := (w.actual d e).val x (m x p)
  have f (x) (p : (X₁ e).member x) : (X₀ u).name x = (X₁ u).name x ∧ (X₀ u).key x = (X₁ u).key x := by
    obtain ⟨_,c,rfl⟩ := P.picked_bad r ((P.inter r e ⟨⟨_,l.1⟩⟩ x).mp (m x p) u l.1)
    exact (w.actual d u).val _ (c.2.1 _).1
  constructor
  · intro x p
    rw [← (f x p).1,← (b x p).1]
    exact h.weak _ (m x p)
  · intro x y p q
    rw [← (f x p).1,← (f y q).1,← (f x p).2,← (f y q).2,← (b x p).2,← (b y q).2]
    exact h.strict _ _ (m x p) (m y q)
  intro x y p q
  rw [← (b x p).1,← (b y q).1,← (b x p).2,← (b y q).2]
  exact h.first _ _ (m x p) (m y q)

variable [LinearOrder S] [LinearOrder L] [LinearOrder J] {last : E} {Z : Table (Old V) Unit L J}

include r in
theorem body {a : O H} {y : Old V} (k : P.kept (view V g) a last) (s : Issued H a y) :
    letI := numOrder H
    letI := numBot (H := H) P.h
    Nonempty (R5WRead.Body P.D (X₀ P.first) (X₀ last) Z P.slots a (Mother H y)) →
    Nonempty (R5WRead.Body P.D (X₁ P.first) (X₁ last) Z P.slots a (Mother H y)) := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  rintro ⟨b⟩
  rw [← w.first_actual d]
  have live (x) (h : Mother H y x) : (X₀ last).member x := by
    obtain ⟨i,t⟩ := h
    obtain ⟨_,_,z,f,q,v,m⟩ := (P.request r _ _).mp k
    obtain rfl := issued_unique s q
    rw [← (v.2 i x).mp t]
    obtain ⟨_,c,l⟩ := P.picked_bad r (m i).1
    rw [← l]
    exact (c.2.1 _).1
  exact ⟨{ b with firstDiff := fun x z h j l => b.firstDiff x z h j (by
    rw [((w.actual d last).val x (live _ h)).2,((w.actual d last).val z (live _ j)).2];exact l) }⟩
end Covers

variable {M : Thin.Model true (n+1) V} {P : Setup C M.toHeadData n K S}
  {T : E → Fibre M.toHeadData K S} [LinearOrder S] [LinearOrder L] [LinearOrder J]
  {last : E} {Z : Table (Old V) Unit L J}

theorem Covers.remaining (w : Covers P g T) (d : TableData C T) (r : P.run g)
    (sameSize : ∀ e, (P.raw e).size = (T e).size)
    (h : Remaining P g last Z) : Remaining (refill P T d) g last Z := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) P.h
  let Q := refill P T d
  let A := P.actual (view V g)
  let B := Q.actual (view V g)
  refine ⟨fun u e l b s => w.shift d r l (h.move u e l b ((w.least d u b).mpr s)),
    fun a k u e l => w.shift d r l (h.change a k u e l),?_,
    fun a y k s => w.body d r k s (h.body a y k s)⟩
  intro _ _ a k u e l x p n v z
  have t := (w.picked d u x).mpr p
  have m : (A e).member x := (P.inter r e ⟨⟨_,l.1⟩⟩ x).mpr
    fun j s => prior_pick M P r (l.2 j s) _ t
  have q := (w.actual d e).val x m
  obtain ⟨b,j,f⟩ := v
  obtain ⟨y,py,ny,lt,sz⟩ := h.send a k u e l x t ((w.selected r u x t).trans n)
    ⟨b,(w.least d e b).mpr j,f.trans_eq q.1.symm⟩ (q.1.trans_lt z)
  have my : (A e).member y := by
    obtain ⟨_,c,rfl⟩ := P.picked_bad r py
    exact (c.2.1 _).1
  have b' := (w.actual d e).val y my
  have sz' : (A e).size = (B e).size := sameSize e
  exact ⟨y,(w.picked d e y).mp py,b'.1.symm.trans (ny.trans q.1),
    q.2.symm.trans_lt (lt.trans_eq b'.2),by rw [← sz'];exact sz⟩
end
end R5WSelection
