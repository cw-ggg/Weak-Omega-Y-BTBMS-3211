import R5ZCantorLiftFrontierLocal
import R5ZStableEntryYRoot
import R5ZFeeOuterGap
import R5ZFeeOuterJoint
import R5ZFeeTreeScan

/-! §11.5. The candidate has actual columns, without any permission test. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZFrontYReturn
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.Failure R5Z.Fee R5Z.Outer
open R5Z.Letter.SupportY (Input input_raw val_num)
open R5Z.Cantor R5Z.Cantor.Queries R5ZZoneYRun R5ZFrontGate
open R5Series.Figure.Affine (num)
variable {H : Weak.Word} {s t : Expr} {x d i : ℕ} {g : Addr}

structure Written (s : Expr) (H : Weak.Word) : Prop where
  eq : s.val = fullHead H
  shape : Shape H

namespace Written
variable (w : Written s H)
include w

theorem input : Input s := input_raw w.eq (prepared w.shape).shape

theorem high (l : 2 < x) (b : x < len s) : 7 < num s.val x := by
  obtain ⟨g,e,_,_,h,_⟩ := w.shape
  have u : s.val.drop 3 = render g := by rw [w.eq,e];rfl
  rw [val_num b];apply h.1
  rw [← u];exact List.mem_drop_iff_getElem.mpr ⟨x-3,by unfold len at b;omega,by simp [Nat.add_sub_of_le l]⟩

theorem second (l : 2 < x) (m : (code s) secondRow 1 x) : (code s) secondRow 2 x := by
  obtain ⟨u,e,_,_,h,_⟩ := w.shape
  have a := w.eq
  rw [e] at a
  exact R5ZRaiseImageY.good_of_scan w.input a (fun _ y => (by decide : 6 < 7).trans (h.1 _ y))
    h.2 l ((Table.bound m).trans_eq (code_n _)) m

/-- Old cells 0 and 1 cannot be strict records in any column of the candidate body. -/
theorem later (l : 2 < x) (r : RecAt (col (code s) x) g i) : 2 ≤ i := by
  by_contra! y
  have b := w.input
  have a := Fee.relative b.first
  rcases a.early (code_order _) r.bit y with rfl|rfl
  · exact lt_irrefl _ (r.later y (R5ZTreeY.linked b l ((Table.bound r.bit).trans_eq (code_n _))))
  have u : 1 ≤ i := (Table.loc r.bit).root
  obtain rfl : i = 1 := by omega
  exact lt_irrefl _ (r.later y (w.second l r.bit))

theorem outer (l : 2 < x) (b : x < len s) : ∃ i g, 2 ≤ i ∧ (code s) g i x ∧ (i = 2 → secondRow < g) := by
  have u := R5ZTreeY.linked w.input l b
  by_cases y : ∃ i g, 2 < i ∧ (code s) g i x
  · obtain ⟨i,h,k,v⟩ := y; exact ⟨i,h,k.le,v,fun e => (k.ne' e).elim⟩
  have a := R5ZStableEntryY.direct_public w.input ⟨⟨_,u⟩,by
    rintro i ⟨h,t⟩;exact le_of_not_gt fun k => y ⟨i,h,k,t⟩⟩ (w.high l b)
  exact ⟨2,_,le_rfl,a,fun _ => public_lt⟩

def LowEnd (A : Table) (z i : ℕ) : Prop :=
  ∀ ⦃j h⦄, A h j i → j ≤ z ∧ (j = z → h ≤ ground)

theorem stop (k : ℕ) (u : LowEnd (code s) (2+d) (3+k+d)) : Outer.Stop (code s) 2 d k := by
  by_cases e : (code s).n ≤ 3+k+d
  · exact .inl e
  have l : 3+k < len s := by rw [code_n] at e;omega
  obtain ⟨i,g,p,y,v⟩ := w.outer (by omega) l
  refine .inr (Outer.low y p (fun _ _ b => (u b).1) ?_)
  intro z h a
  exact ((u a).2 rfl).trans_lt (first_lt.trans ((v z.symm).trans_le (raised _ _ _)))

end Written

/-- A D entrance supplies the second row, hence the requisite old section. -/
theorem root {A : Table} (a : Fee.Anchors A) (o : A.Ordered) (u : A secondRow 2 x) :
    A.Return 2 x := by
  apply freeze _ u
  intro i h v
  rcases a.early o v (Table.lt v) with rfl|rfl
  · exact first_lt.le
  exact le_rfl

theorem ceiling {A : Table} (a : Fee.Anchors A) (o : A.Ordered) (r : LastReturn A 2 x)
    (v : SlotMax A x 2 secondRow) : Outer.Ceiling A x secondRow := by
  intro i h y
  rcases lt_or_ge i 2 with l|l
  · rcases a.early o y l with rfl|rfl
    · exact first_lt.le
    exact le_rfl
  exact le_of_not_gt fun m => public_lt.not_ge (v.high (r.bound o (Loc.head _ _ _) l y (a.at_public o y m).1))

end R5ZFrontYReturn
