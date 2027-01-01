import R5ZSelfReverseRun
/-! 任意有限个额外物理检查覆盖前缀，必有一个保留完整序型和两块反例。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5ZSelfReverse
open R5ZHZYCover R5WCode Encodable OneY.PairPTO.ACA Second Ordinal
open OmegaY.PTO.Gap Thin Reduct
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5ZFullPairRank.Height (relation)
open R5TriProbe (R)
open R5PointAnchor (code)
open scoped R5WCode
noncomputable section
variable {m n : ℕ} {X : Type} {V : ℕ → X → X → Prop}

def both (n : ℕ) (F : Screen) : Raw.Pred := fun {_} _ _ {W} _ i =>
  (screen n).pass W i ∧ F.pass W i

theorem joint (n : ℕ) (F : Screen) : Raw.PRPred (both n F) :=
  (call_pr _ (screen n).bit.bounded Raw.PR.id Raw.PR.id).and
    (call_pr _ F.bit.bounded Raw.PR.id Raw.PR.id)

def part (n : ℕ) (F : Screen) := (Screen.uniform (joint n F)).choose

theorem passes (n : ℕ) (F : Screen) {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}
    (A : RawModel W) (i : N) : (part n F).pass W i ↔ (screen n).pass W i ∧ F.pass W i :=
  (Screen.uniform (joint n F)).choose_spec.2 A i

theorem holds (n : ℕ) (F : Screen) (i : ℕ) : (part n F).keep i ↔ (screen n).keep i ∧ F.keep i := by
  rw [part,(Screen.uniform (joint n F)).choose_spec.1,both,Screen.pass,Screen.pass,
    (screen n).bit.std,F.bit.std]

theorem project (F : Screen) (M : Bare.Ground V) (h : (part n F).Counter M) : (screen n).Counter M := by
  letI := numOrder M.toHeadData
  obtain ⟨z,A,d,t,a,u,c,p⟩ := h
  exact ⟨z,A,d,t,a,u,c,fun i => ((passes _ F A _).mp (p i)).1⟩

theorem stopped (n : ℕ) (F : Screen) : Bare.proves (Bare.plus 3) (part n F).order :=
  (part n F).proves (fun M g a h => impossible M g a (project F M h))

def mask (n : ℕ) (F : Screen) (u : Ticket n) := F.keep (R5WCode.physical 1 u.val)

local instance order (F : Screen) : IsWellOrder _ (relation F.order) := F.order.wo

theorem filtered (n : ℕ) (F : Screen) : (part n F).order.otp =
    type (Subrel (relation (screen n).order) (mask n F)) := by
  have from_sub (x : Subtype (mask n F)) : Descent.inside standard (part n F).dom x.val.val := by
    obtain ⟨a,b,c⟩ := ((screen n).std _).mp x.val.property
    exact ((part n F).std _).mpr ⟨a,b,(holds _ _ _).mpr ⟨c,x.property⟩⟩
  let f : Subrel (relation (screen n).order) (mask n F) ↪r relation (part n F).order := {
    toFun := fun x => ⟨x.val.val,from_sub x⟩
    inj' := by intro x y e;have v := congrArg Subtype.val e;exact Subtype.ext (Subtype.ext v)
    map_rel_iff' := Iff.rfl }
  have surj : Function.Surjective f := by
    intro i
    obtain ⟨a,b,c⟩ := ((part n F).std _).mp i.property
    obtain ⟨u,v⟩ := (holds _ _ _).mp c
    exact ⟨⟨⟨i.val,((screen n).std _).mpr ⟨a,b,u⟩⟩,v⟩,rfl⟩
  exact (RelIso.ofSurjective f surj).symm.ordinalType_congr

def Covers (n : ℕ) (F : Fin m → Screen) := ∀ x, Ext n x → ∃ i, (F i).keep (encode (code x))

theorem full_piece {F : Fin m → Screen} (h : Covers n F) : ∃ i, (part n (F i)).order.otp = R (gate n) := by
  let L := relation (screen n).order
  have c (x : Ticket n) : ∃ i, mask n (F i) x := by
    obtain ⟨i,b⟩ := h _ (seen x)
    refine ⟨i,?_⟩
    rw [mask,R5WCode.physical,text];exact b
  have e : type L = R (gate n) := exact_order n
  by_contra! a
  apply lt_irrefl (type L)
  conv => rhs;rw [e,←fixed n]
  apply Mixed.shuffle (fun i => mask n (F i)) c
  intro i
  rw [fixed,←filtered]
  refine lt_of_le_of_ne ?_ (a i)
  rw [filtered,←e]
  exact type_le_iff'.mpr ⟨Subrel.relEmbedding _ _⟩

def FailsTwo (F : Screen) := ∃ (X : Type) (V : ℕ → X → X → Prop) (M : Bare.Ground V),
    Bare.Global M.toHeadData 2 ∧ BareRun.Named M.toHeadData ∧ F.Counter M

theorem full_fails {F : Screen} (h : F.order.otp = R (gate (n+1))) : FailsTwo F := by
  by_contra a
  unfold FailsTwo at a
  push Not at a
  have p : Bare.proves (Bare.plus 2) F.order := F.proves (fun {X V} M => a X V M)
  have u := Bare.global_strict (by decide : 0 < 2) p
  rw [h,←exact_order] at u
  exact (threshold n).1.not_gt u
end
end R5ZSelfReverse
