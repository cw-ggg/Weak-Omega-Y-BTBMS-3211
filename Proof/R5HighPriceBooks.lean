import R5HighPrice
import R5WGoodPartBlocks

/-! 在实际 K+1 阶解码器上，将后 K+1 个段接入旧部的取秩与读图引理。
    比较上界可以等于 P_(K+1)，最前的顶字段不向旧部申请秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5HighPrice
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open R5WChanges R5WPrices R5WRegister Classical R5WChart HeadClock HullTriangle BoundedDef
noncomputable section
variable {U A C J : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {K n : ℕ} {D : R5WCode.Decoder (K+1)} [LinearOrder A] [LinearOrder C] [LinearOrder J]
  {P : R5WKeys.Parts H A J} {F : Alphabet A C} {T : Table R D P F K n}
  {Y : Rows H}

structure Actual (T : Table R D P F K n) (Y : Rows H) : Prop where
  row : ∀ x : Y.Occ, T.Row x.val.1
  length : ∀ x : Y.Occ, x.val.2 < T.len x.val.1
  pos : ∀ x : Y.Occ, F.cap 0 < P.height x.val.1 (Y.clear x.val.1)

namespace Actual
variable (u : Actual T Y)

include u in
theorem audit : Audit R D P F Y where
  names := T.names
  test := T.test
  read x := (u.row x).prefix (u.length x)
  bound x i l := by
    have b := (u.row x).bounds i (((R5WBlocks.lt_next R).mp l).trans_lt (u.length x))
    exact ⟨b.1,b.2.trans_lt (F.strict (Nat.lt_succ_self _))⟩
  pos := u.pos

theorem tails (x : Y.Occ) (a : Fin (K+1)) :
    u.audit.tails x a.succ = T.segment x.val.1 x.val.2 a := by
  unfold Audit.tails Alphabet.Split.tails Audit.split
  simp only [Fin.val_succ,Nat.succ_sub_succ_eq_sub]
  rfl

include u in
theorem length_segment (x : Y.Occ) (a : Fin (K+1)) :
    ∃ k, ∀ j, T.segment x.val.1 x.val.2 a j ≠ ⊥ ↔ j < k := by
  rw [← u.tails x a]
  exact R5WGoodPart.length_exists u.audit a.succ x

variable {G : Fin (K+1) → Type} [∀ a, LinearOrder (G a)]
  {L : ∀ a, R5WClock.LocalOrder H (G a)} {b : Letters P F}

/-- 每段只需局部序、真值相符的编码和每个端点的旧前段表。 -/
theorem prices (books : ∀ a, Book b (L a))
    (cover : ∀ a x, ∃ y, (books a).row y = u.audit.tails x a.succ)
    (tab : ∀ a y, ∃ s r, (L a).Table y s r) :
    ∃ z : Ranks H C K, (∀ x : Y.Occ, T.covered z x.val.1 x.val.2) ∧
      (∀ a, BoundedDef.Eval V {fun x => (Y.ticket x).val} mark
        (fun x => z.rank a (T.segment x.val.1 x.val.2 a))) ∧
      ∀ a (x : Y.Occ) y, (books a).row y = T.segment x.val.1 x.val.2 a →
        (L a).Price y (z.rank a (T.segment x.val.1 x.val.2 a)) := by
  choose f inc spec using fun a => R5WLogic.rank_of_tables (L a) (tab a)
  let p : ∀ a, R5WLogic.Prices (L a) := fun a => ⟨f a,inc a,spec a⟩
  let dom := fun a => Set.range (books a).row
  let rank := fun a w => if m : w ∈ dom a then f a m.choose else HeadClock.zero H
  have eval (a y) : rank a ((books a).row y) = f a y := by
    have m : (books a).row y ∈ dom a := ⟨y,rfl⟩
    simp only [rank,dif_pos m,(books a).inj m.choose_spec]
  let z : Ranks H C K := ⟨fun a w => w ∈ dom a,rank,by
    rintro a u v ⟨i,rfl⟩ ⟨j,rfl⟩ r
    rw [eval,eval]
    exact inc a (((books a).lt i j).mpr r)⟩
  choose g hit using cover
  have rep (a x) : (books a).row (g a x) = T.segment x.val.1 x.val.2 a :=
    (hit a x).trans (u.tails x a)
  refine ⟨z,fun x a => ⟨_,rep a x⟩,fun a => ?_,fun a x y e => ?_⟩
  · have eq (x : Y.Occ) : z.rank a (T.segment x.val.1 x.val.2 a) = f a (g a x) := by
      rw [← rep]; exact eval ..
    simp only [eq]
    exact (p a).rank_eval (Book.read u.audit b (books a) a.succ (g a) (hit a))
  rw [← e,spec]
  exact (eval a y).symm

end Actual
end
end R5HighPrice
