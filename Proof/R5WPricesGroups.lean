import R5WPricesOld

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WPrices
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open R5WChanges R5WChart Classical HeadClock R5WRegister R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A C B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : Nat} {D : R5WCode.Decoder n} [LinearOrder A] [LinearOrder C] [LinearOrder B]
  {P : R5WKeys.Parts H A B} {F : Alphabet A C} {Y : Rows H}
  {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)] {L : ∀ i, R5WClock.LocalOrder H (G i)}

structure Archive (a : Audit R D P F Y) (L : ∀ i, R5WClock.LocalOrder H (G i)) where
  letters : Letters P F
  book : ∀ i, Book letters (L i)
  cover : ∀ i x, ∃ g, (book i).row g = a.tails x i

namespace Archive
variable {a : Audit R D P F Y} (c : Archive a L)

def vector (x : Y.Occ) : Lex (∀ i, G i) := toLex fun i => (c.cover i x).choose

theorem rep (x : Y.Occ) (i : Fin (n+1)) : (c.book i).row (c.vector x i) = a.tails x i :=
  (c.cover i x).choose_spec

theorem lt {x y : Y.Occ} (h : Diff (a.full x) (a.full y)) : c.vector x < c.vector y := by
  obtain ⟨i,e,l⟩ := (a.split x).compare R (a.split y) h
  refine ⟨i,fun j b => (c.book j).inj ?_,((c.book i).lt ..).mpr ?_⟩
  · exact (c.rep x j).trans ((e j b).trans (c.rep y j).symm)
  rw [c.rep,c.rep];exact l

theorem eq {x y : Y.Occ} (h : a.full x = a.full y) : c.vector x = c.vector y := by
  apply ofLex.injective
  funext i
  exact (c.book i).inj ((c.rep x i).trans ((congrFun (a.equal h) i).trans (c.rep y i).symm))

def groups : Groups Y L where
  word := c.vector
  strict := by
    rintro ⟨⟨r,i⟩,h⟩ ⟨⟨s,j⟩,g⟩ e l
    change r = s at e
    subst s
    have b : i < j := (R5WKeys.num_order a.names _ _ R.less).mp l
    have t : R.S i < R.S j := (R5WBlocks.lt_next R).mpr ((R5WBlocks.next R).mpr b)
    exact c.lt ((a.read ⟨(r,j),g⟩).rise t)
  read i := Book.read a c.letters (c.book i) i (fun x => c.vector x i) (fun x => c.rep x i)

def paid : Paid R c.groups (F.cap 0) where
  full := a.full
  positive := a.positive
  compare x y := by
    refine ⟨fun h => ?_,c.lt⟩
    rcases tri R D a.names P x.val.1 y.val.1 (R.S x.val.2) (R.S y.val.2) with l|e|l
    · exact l
    · exact (h.ne (c.eq e)).elim
    exact (h.not_ge (c.lt (x := y) (y := x) l).le).elim
  same x y := by
    refine ⟨fun h => ?_,c.eq⟩
    rcases tri R D a.names P x.val.1 y.val.1 (R.S x.val.2) (R.S y.val.2) with l|e|l
    · exact ((c.lt (x := x) (y := y) l).ne h).elim
    · exact e
    exact ((c.lt (x := y) (y := x) l).ne h.symm).elim

theorem merged (p : ∀ i, R5WLogic.Prices (L i)) (x y : Y.Occ) (b : Bool) :
    R5WChart.paid (c.groups.source p) x b = R5WChart.paid (c.groups.source p) y b ↔ a.full x = a.full y := by
  change _ ↔ c.paid.full x = c.paid.full y
  rw [← c.paid.same x y,le_antisymm_iff,← not_lt,← not_lt,c.groups.paid_iff,c.groups.paid_iff]
  simp only [lt_self_iff_false,and_false,or_false]
  exact (and_congr not_lt not_lt).trans le_antisymm_iff.symm
end Archive
end
end R5WPrices
