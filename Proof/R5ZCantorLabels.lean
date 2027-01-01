import R5ZCantorFinite
/-! Exact initial segment for moveSmall on canonical powers. Labels use natural indices. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Z.Cantor.Small
open Form
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open Ordinal hiding zero
open scoped Ordinal
open R5Translator (Translation EqualRank)
open R5ZFan (finite)
open BTBMS (Forest)
open Weak (Word)
open Roots (raw)
variable {α : Type} {r : α → Ordinal.{0}} {a : Form α}

theorem bounded (h : Normal r a) : (∀ x ∈ leaves a, r x < limit) ↔ val r a < limit := by
  refine ⟨fun q => ?_,fun v x k => (supported h x k).2.trans_lt v⟩
  by_contra! u
  obtain ⟨x,k,m⟩ := h.find (R5Global.Layers.Eps.limit 1).2.1 u
  exact (q x (first_mem k)).not_ge m

def program := Exchange.translation leavesMap

theorem intervalY (x : GeneratedExpr) :
    (∃ z, program.toOrdinary (raw x) = some z) ↔ rho x < limit := by
  obtain ⟨h,g⟩ := Weak.decompose_rank x
  rw [← g,← bounded h]
  exact (Exchange.exactY leavesMap x).trans (forall_congr' fun y =>
    forall_congr' fun m => exactY (supported h y m).1)

theorem intervalB (x : Cut) :
    (∃ w, program.toWeak x.val.val = some w) ↔ R x < limit := by
  obtain ⟨h,g⟩ := BT.read x
  rw [← g,← bounded h]
  exact (Exchange.exactB leavesMap x).trans (forall_congr' fun z =>
    forall_congr' fun m => exactB (supported h z m).1)

theorem graph (w : Word) (z : Forest) : program.toOrdinary w = some z ↔
    EqualRank w z ∧ Y.score w < limit := by
  constructor
  · intro h
    refine ⟨program.sound h,?_⟩
    obtain ⟨x,y,rfl,rfl,_⟩ := program.sound h
    rw [y_score];exact (intervalY x).mp ⟨_,h⟩
  rintro ⟨⟨x,y,rfl,rfl,v⟩,h⟩
  rw [y_score] at h
  obtain ⟨z,g⟩ := (intervalY x).mpr h
  obtain ⟨p,q,k,rfl,t⟩ := program.sound g
  obtain rfl := Roots.raw_injective k
  exact (show q = y from B.unique (t.symm.trans v)) ▸ g

abbrev Label := Sized ℕ

structure Alphabet (α : Type) where
  rank : α → Ordinal.{0}
  name : ℕ → α
  index : α → Option ℕ
  exactIndex : ∀ {x i}, index x = some i ↔ x = name i
  value : ∀ n, rank (name n) = score n
  identify : ∀ x y, ω ^ rank x = rank x → rank x = rank y → x = y

namespace Alphabet
variable (A : Alphabet α) {s : Sized α} {t : Label}

def label (s : Sized α) := changeNames A.index s
def restore (t : Label) := changeNames (fun i => some (A.name i)) t

theorem read (h : Normal A.rank s.term) : (∃ t, A.label s = some t) ↔ val A.rank s.term < limit := by
  rw [label,accepts,← bounded h]
  refine forall_congr' fun x => forall_congr' fun m => ?_
  have e := (supported h x m).1
  rw [← range e]
  exact exists_congr fun i => A.exactIndex.trans ⟨by rintro rfl;exact (A.value i).symm,
    fun u => A.identify _ _ e (u.symm.trans (A.value i).symm)⟩

theorem write (t : Label) : ∃ s, A.restore t = some s :=
  accepts.mpr (fun _ _ => ⟨_,rfl⟩)

theorem back (s : Sized α) (t : Label) :
    (∃ u, A.label s = some u ∧ u.term = t.term) ↔
      ∃ u, A.restore t = some u ∧ u.term = s.term := by
  apply change_inverse
  intro x y;rw [A.exactIndex,Option.some.injEq,eq_comm]

theorem label_value (h : Normal A.rank s.term) (g : A.label s = some t) :
    Normal score t.term ∧ val score t.term = val A.rank s.term := by
  have m : run A.index s.budget s.term = some t.term := change_iff.mp ⟨_,g,rfl⟩
  have q : ∀ x i, A.index x = some i → A.rank x = score i := by
    intro x i b;rw [A.exactIndex.mp b,A.value]
  exact ⟨normal q m h,(evaluation q m).1.symm⟩

theorem restore_value (h : Normal score t.term) (g : A.restore t = some s) :
    Normal A.rank s.term ∧ val A.rank s.term = val score t.term := by
  have m : run (fun i => some (A.name i)) t.budget t.term = some s.term := change_iff.mp ⟨_,g,rfl⟩
  have q : ∀ i x, some (A.name i) = some x → score i = A.rank x := by
    intro i x e;rw [← Option.some.inj e,A.value]
  exact ⟨normal q m h,(evaluation q m).1.symm⟩

theorem common {u : Sized α} (h : Normal A.rank s.term) (v : Normal A.rank u.term)
    (p : A.label s = some t) {b : Label} (q : A.label u = some b) :
    t.term = b.term ↔ val A.rank s.term = val A.rank u.term := by
  obtain ⟨f,l⟩ := A.label_value h p
  obtain ⟨g,k⟩ := A.label_value v q
  rw [← l,← k]
  exact ⟨congrArg (val score),Normal.unique (fun _ _ _ m => increase.injective m) f g⟩
end Alphabet

noncomputable def Yα : Alphabet Word := ⟨Y.score,weak,indexY,weak_iff,scoreY,Y.identify⟩
noncomputable def Bα : Alphabet Forest := ⟨B.score,finite,indexB,ordinary_iff,scoreB,B.identify⟩

def labelsY (w : Word) := changeNames indexY (Weak.decompose w)
def labelsB (x : Forest) := changeNames indexB (BT.cnf x)
def buildY (t : Label) := (changeNames (fun n => some (weak n)) t).map Weak.assemble
def buildB (t : Label) := (changeNames (fun n => some (finite n)) t).map BT.expand

theorem labelY_iff (x : GeneratedExpr) : (∃ t, labelsY (raw x) = some t) ↔ rho x < limit :=
  (Yα.read (Weak.decompose_rank x).1).trans (by rw [show Yα.rank = Y.score from rfl,(Weak.decompose_rank x).2])

theorem labelB_iff (x : Cut) : (∃ t, labelsB x.val.val = some t) ↔ R x < limit :=
  (Bα.read (BT.read x).1).trans (by rw [show Bα.rank = B.score from rfl,(BT.read x).2])

theorem numericalY {x : GeneratedExpr} {t : Label} (g : labelsY (raw x) = some t) :
    Normal score t.term ∧ val score t.term = rho x := by
  obtain ⟨h,r⟩ := Weak.decompose_rank x
  obtain ⟨p,q⟩ := Yα.label_value h g
  exact ⟨p,q.trans r⟩

theorem numericalB {x : Cut} {t : Label} (g : labelsB x.val.val = some t) :
    Normal score t.term ∧ val score t.term = R x := by
  obtain ⟨h,r⟩ := BT.read x
  obtain ⟨p,q⟩ := Bα.label_value h g
  exact ⟨p,q.trans r⟩

theorem builtY {t : Label} (h : Normal score t.term) :
    ∃ x : GeneratedExpr, buildY t = some (raw x) ∧ rho x = val score t.term ∧
      ∃ v, labelsY (raw x) = some v ∧ v.term = t.term := by
  obtain ⟨s,g⟩ := Yα.write t
  obtain ⟨p,q⟩ := Yα.restore_value h g
  obtain ⟨x,e,r⟩ := Weak.assemble_rank _ p
  refine ⟨x,Option.map_eq_some_iff.mpr ⟨_,g,e⟩,r.trans q,?_⟩
  apply (Yα.back (Weak.decompose (raw x)) t).mpr
  exact ⟨s,g,by rw [← e,Weak.decompose_assemble s p]⟩

theorem builtB {t : Label} (h : Normal score t.term) :
    ∃ x : Cut, buildB t = some x.val.val ∧ R x = val score t.term ∧
      ∃ v, labelsB x.val.val = some v ∧ v.term = t.term := by
  obtain ⟨s,g⟩ := Bα.write t
  obtain ⟨p,q⟩ := Bα.restore_value h g
  obtain ⟨x,e,r⟩ := BT.output _ p
  refine ⟨x,Option.map_eq_some_iff.mpr ⟨_,g,e⟩,r.trans q,?_⟩
  apply (Bα.back (BT.cnf x.val.val) t).mpr
  exact ⟨s,g,by rw [← e,BT.cnf_expand s p]⟩

end R5Z.Cantor.Small
