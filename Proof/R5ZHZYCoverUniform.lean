import R5ZHZYCover
/-! 直接从模型内原始递归谓词得到一致的检查程序和标准秩界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZHZYCover
open OmegaY.PTO.Gap Thin OneY.PairPTO.ACA Second R5WCode R5KProgram
open Denumerable TBMS.Native R5ZFullPairRank R5TriProbe
open scoped Classical
variable {k b : ℕ}

theorem least (x : Earlier k b) {i : ℕ} (p : 0 < i)
    (h : R5WCode.read 1 (check 1) i = some (R4Validity.enc x.val.val)) : history x ≤ i :=
  Nat.find_min' (witnessed x) ⟨p,h⟩

theorem prim {f : ℕ → ℕ} {c : Nat.Partrec.Code} (h : Built f c) : Nat.Primrec f := by
  induction h with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | pair _ _ a b => exact .pair a b
  | comp _ _ a b => exact .comp a b
  | prec _ _ a b => exact .prec a b

namespace Screen

theorem uniform {P : Raw.Pred} (h : Raw.PRPred P) :
    ∃ F : Screen, F.keep = P RawModel.standardModel ∧
      ∀ {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}
        (M : RawModel W) (x : N), F.pass W x ↔ P M x := by
  obtain ⟨t,q⟩ := Finite.uniformTest (r := fun i _ => P RawModel.standardModel i)
    (h.pre Raw.PR.id.left) (fun i j => by
      let M := RawModel.standardModel
      change P M (M.left (M.pair i j)) ↔ P M i
      rw [M.left_pair])
  have pr := (Primrec.nat_iff.mpr (prim t.built)).comp (Primrec₂.natPair.comp Primrec.id Primrec.id)
  refine ⟨⟨_,?_,t⟩,rfl,fun M i => (q M i i).trans (by rw [M.left_pair])⟩
  apply (Primrec.eq.comp pr (Primrec.const 1)).of_eq
  intro i
  simp only [Nat.unpair_pair]
  split <;> simp_all

theorem rank (F : Screen)
    (ok : ∀ x : Earlier k b, F.keep (Encodable.encode (R4Validity.enc x.val.val))) :
    R (branch k b) ≤ F.order.otp := by
  letI := R5TriProbe.order (branch k b)
  letI : IsWellOrder _ (Height.relation F.order) := F.order.wo
  exact (Ordinal.type_le_iff' (s := Height.relation F.order)).mpr ⟨F.embedding ok⟩

end Screen

theorem interval (w : Data k b) : R (branch k b) ≤ w.screen.order.otp ∧
    w.screen.order.otp < OneY.PairPTO.seedRank (k+3) :=
  ⟨w.screen.rank (w.screen.checked w.start w.step w.sound),
    Bare.global_strict (Nat.succ_pos _) (w.screen.provable w.supply)⟩
end R5ZHZYCover
