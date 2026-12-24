import R5WGoodPartPaid
import R5WKeysRun
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5WGoodPart
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open BoundedDef HullTriangle R4Forest R5WInternal R5WFreeze R5WChanges R5WChart Classical
open R5WLogic HeadClock R5WRegister R5WDescent R5WPrices R5WChoose R5WArrivals
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A C B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {n : Nat} {M : Thin.Model true (n+1) V} {Q : Raw (Tests V)}
  {K L : Type} [LinearOrder K] [LinearOrder L] {E : Type} [LinearOrder E] {J : Events V E}

theorem optimal (S : Setup J M.toHeadData n K (O M.toHeadData)) {g : U}
    (run : S.run g) (ph : R5WLimits.Physical M S)
    (sz : ∀ x y, S.p.rank x ≤ S.p.rank y → (S.raw S.first).size x ≤ (S.raw S.first).size y) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) S.h
    ∀ x, S.picked (view V g) S.first x → (S.raw S.first).selected S.D x := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) S.h
  intro x t
  have one (a) (hit : S.hit (S.raw S.first) a x) : (S.raw S.first).selected S.D x := by
    obtain ⟨v,c,_⟩ := hit_bad S.h S.p _ a x S.D hit
    have w := Sheet.fixed (S.data.pool a)
    obtain ⟨d,read,r,_,_,step,done⟩ := w.column S.names S.h S.p S.first S.D S.adm ⟨v,c⟩
    have ok := compress S.names S.h S.p (bad_edges M S.names S.h w S.first (ph.bottom a) S.D S.adm)
      ph.priority read step
    obtain ⟨j,h⟩ := hit
    rw [← (r j x).mp h]
    exact (done ok).selected sz j
  exact ((S.first_picked run x).mp t).elim (one _) (fun ⟨_,_,f⟩ => one _ f)

variable [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}

variable (R)
variable {u : Num V → Old V} (names : BareRun.Named M.toHeadData) (ad : Admissible M.toHeadData u)
  (k : Keys V K) (p : Ranking M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers Q)
  (J₀ : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    J₀.admissible = Admissible M.toHeadData)

local notation "S₀" => bareSetup R names ad k p h J₀ adm
local notation "g₀" => Classical.choose (execute M S₀)
local notation "Y₀" => R5WFreeze.selected R names ad k p h J₀ adm
local notation "Z₀" => Setup.raw S₀ (Setup.first S₀)
local notation "picked₀" => Setup.picked S₀ (view V g₀) (Setup.first S₀)

theorem active_test (need : Need R names ad k p h J₀ adm) : ActiveTest Y₀ := by
  have w : Var {old} (old (V := V)) := rfl
  refine ⟨Rows.active_def _ (r := Prod.fst) (i := Prod.snd) (.inl (w.fst _)) (Term.snd _ _),?_⟩
  intro b
  obtain ⟨c,q⟩ := need b
  have d : Bare.Endpoint.Local.Def M.toHeadData {old} (fun x => Mem (part V) x c) :=
    .mem (.inl rfl) (.const _ (.old c.property))
  refine ⟨_,(d.fst nat).and (Safe.active R names),?_⟩
  rintro ⟨x,i⟩ m
  exact (and_congr_left (q x (m _ (w.fst _)) i)).trans (trim_iff (rows R names) S₀ g₀ x i).symm

theorem sender (z : (Y₀).Occ) : picked₀ z.val.1 := by
  have pick := ((trim_iff (rows R names) S₀ g₀ _ _).mp z.property).1
  have run := (execute M S₀).choose_spec.1
  have l : (S₀).first < R5WChart.middle _ := by_row _ (by simp [bareSetup,R5WChart.setup,R5WChart.row,R5WChart.middle,R5WChart.first,R5WChart.single,site])
  let S := S₀
  have mem : ((S₀).actual (view V g₀) (R5WChart.middle _)).member z.val.1 := by
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    obtain ⟨d,q,r⟩ := S.picked_bad run pick
    exact r ▸ (q.2.1 ⊥).1
  exact ((S₀).inter run _ ⟨⟨_,l⟩⟩ _).mp mem _ l

omit [LinearOrder L] in
theorem raw_bound (f : Num V → Num V) (key : Old V → L) (cost : Ranking M.toHeadData)
    (a : Label M.toHeadData) :
    ∃ b : Old V, ∀ x, (R5WBlocks.pool R f M.toHeadData key cost).member x ∨
      (Z₀).member x ∧ (Z₀).name x ≤ a → Mem (part V) x b := by
  let H := M.toHeadData
  obtain ⟨b,nums,bd⟩ := pool_bound R names ad (R5WChoose.tag a)
  have m : Matches R names ad ((rows R names).bare (grid M)) k S₀ := ⟨rfl,rfl,rfl⟩
  refine ⟨b,fun x v => ?_⟩
  rcases v with ⟨_,z,_,_,rfl⟩|⟨⟨t,r,s,c⟩,l⟩
  · exact nums z
  rw [signed m (R5WKeys.barePhysical R names) t r _ c] at l
  exact bd t ((lt_next H t).le.trans ((strict_tag H).monotone l)) x r s c
end
end R5WGoodPart
