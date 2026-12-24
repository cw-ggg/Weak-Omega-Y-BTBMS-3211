import R5WLetterRowsRead
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5WLetterRows
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WFreeze R5WGoodPart R5WArrivals R5WJoin
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : R5WCode.Decoder n} {Q : R5WHistory.Extra n}
  {U Y : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) (i : Fin (n+1))
local notation "H₀" => M.toHeadData
open R5WBranches (numeral)

/-- 单个余高的来源票据、实址行图和逐项读法。 -/
theorem make (active : ActiveTest X.rows) (G : Grid R H₀) (c : X.C) :
    ∃ (g : Old V) (m : Num V) (kid : Num V → Old V), Used X.audit i c →
      Reads X i G (X.letters.code c) g ∧ Graph.OnDomain (part V) g (numeral H₀ m) ∧
      (∀ j, smallLt H₀ j m → R5WDescent.At H₀ g j (kid j)) ∧
      ∃ z : X.rows.Occ, ∃ j v, X.audit.tails z i j = ↑c ∧
        Frame R (mother H₀ R z.val.1) (finger X i z.val.1 z.val.2 j) v ∧
        let q := dataAt X i z.val.1 z.val.2 j v
        Canonical X i (X.letters.code c) (ticket H₀ z.val.1 q) ∧ m = count R q ∧
        ∀ k, k < count R q → Store R H₀ z.val.1 (numeral H₀ (child R q k)) (kid k) := by
  by_cases h : Used X.audit i c
  case neg => exact ⟨X.letters.code c,R.zero,fun _ => X.letters.code c,fun a => (h a).elim⟩
  obtain ⟨s,can,_⟩ := canonical_unique X i active h
  obtain ⟨z,j,v,⟨d,t,eq⟩,f,rfl⟩ := can.1
  obtain rfl := X.letters.inj eq
  let q := dataAt X i z.val.1 z.val.2 j v
  obtain ⟨g,b,dom,a⟩ := build R X.names G (slots X z) q
  have get (k) : ∃ y, k < count R q → R5WDescent.At H₀ g k y ∧
      Store R H₀ z.val.1 (numeral H₀ (child R q k)) y := by
    by_cases l : k < count R q
    · obtain ⟨y,u⟩ := a _ l; exact ⟨_,fun _ => u⟩
    exact ⟨g,fun e => (l e).elim⟩
  choose kid ok using get
  exact ⟨g,_,kid,fun _ => ⟨⟨_,can,b⟩,dom,fun k l => (ok k ((R5WKeys.num_order X.names _ _ R.less).mp l)).1,
    z,j,v,t,f,can,rfl,fun k l => (ok k l).2⟩⟩

/-- 在实际候选中选唯一的优先票据。保留所有同码来源，只有该票据参与旧图读取。 -/
theorem actual (active : ActiveTest X.rows) : ∃ B : Data X i, Located X i B ∧
    ∃ G : Grid R H₀, ∀ c, Used X.audit i c → Reads X i G (X.letters.code c) (B.row c) := by
  obtain ⟨G⟩ := R5WBlocks.Scan.grid (H := H₀) scan width R X.names width_pr
  choose row len kid p using make X i active G
  have r : Test H₀ (up {old} old)
      (fun z => ∃ c, Used X.audit i c ∧ X.letters.code c = z.1 ∧ row c = z.2) := by
    apply (reads_test X i active G).congr
    rintro ⟨a,g⟩
    constructor
    · intro l
      obtain ⟨s,q,_⟩ := id l
      obtain ⟨z,j,_,⟨c,t,rfl⟩,_⟩ := q.1
      have u : Used X.audit i c := ⟨z,j,t⟩
      exact ⟨c,u,rfl,unique X i (p c u).1 l⟩
    rintro ⟨c,u,rfl,rfl⟩;exact (p c u).1
  refine ⟨⟨row,len,kid,_,(inputs X).named.read,r,fun c u => (p c u).2.1,
    fun c u => (p c u).2.2.1,rfl⟩,?_,G,fun c u => (p c u).1⟩
  intro c u
  obtain ⟨z,j,v,t,f,_,b⟩ := (p c u).2.2.2
  exact ⟨z,j,v,t,f,b⟩

theorem rows (early : X.Early) : ∃ B : Data X i, Located X i B := by
  obtain ⟨B,h,_⟩ := actual X i (X.active early)
  exact ⟨B,h⟩
end
end R5WLetterRows
