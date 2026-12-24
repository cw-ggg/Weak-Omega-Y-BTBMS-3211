import R5WModelReviewInterval
import R5WModelReviewGap
import R5WModelReviewRoot
import R5WModelReviewRun

/-! Conditional composition on one naming expansion, one decoder and one
reconstructed graph. The actual block and cut laws remain inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WModelReview
open OmegaY.PTO OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R4Forest R5WDescent R5WChoose R5WSeed R5WCode R5WHistory R5WInternal R5KProgram
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {n m : ℕ} {M : Thin.Model true (n+1) V}
  {D : Decoder m} {T : BitTest (good m)} {Q : Extra m} {A : Raw (Tests V)}

/-- The actual forest input, followed by cut data for its selected roots. -/
def ForestData (M : Thin.Model true (n+1) V) (names : BareRun.Named M.toHeadData)
    (a : letI := numOrder M.toHeadData; KeyDecode.Numbers A) (D : Decoder m) (d : Num V → Num V) : Prop :=
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) a
  ∃ (L J : Type) (_ : LinearOrder L) (_ : LinearOrder J)
    (Z : Table (Old V) Unit L J) (p : Ranking H), Nonempty (Roots H D d Z p) ∧
    ∀ (F : Tails (Num V) (Old V)) (adm : F.admissible = Admissible H), F.shift = (PA.numbers A).plus →
    ∀ u, Best Z F p.rank () u → ∃ (E K S : Type) (_ : LinearOrder E) (_ : LinearOrder K)
      (_ : LinearOrder S) (B : Stage M E K S), Nonempty (Children H Z (B.raw B.first) u) ∧
        B.Laws names a Z F adm

/-- The branch uses the actual additive tails and transfers the seed directly
to the raw first table, before its filter for positive requests. -/
theorem forest_stop (names : BareRun.Named M.toHeadData)
    (a : letI := numOrder M.toHeadData; KeyDecode.Numbers A) (mix : NatPlus.Mixed M.toHeadData A)
    {d : Num V → Num V} (old : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d))
    (l : letI := numOrder M.toHeadData; ∀ i j, i < j → D.lower (Tests V) (d j) (d i))
    (data : ForestData M names a D d) : False := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) a
  obtain ⟨L,J,_,_,Z,p,⟨root⟩,after⟩ := data
  obtain ⟨F,adm,sh⟩ := R5WLogic.old_tails names a mix
  obtain ⟨u,best,sel⟩ := root.choose names a old l F adm
  obtain ⟨E,K,S,_,_,_,B,⟨child⟩,laws⟩ := after F adm sh u best
  obtain ⟨v,c,_⟩ := zero_pool names a child F adm best.valid sel
  exact B.stop names a Z F adm laws ⟨v,c⟩

def Build (D : Decoder m) (Q : Extra m) (n : ℕ) :=
  ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V)
    (names : BareRun.Named M.toHeadData), letI := numOrder M.toHeadData
    ∀ [Zero (Num V)] (R : RawModel (Tests V)) (a : KeyDecode.Numbers R.toRaw),
    NatPlus.Mixed M.toHeadData R.toRaw → ∀ d h, Column R M.toHeadData D Q d h →
      ForestData M names a D d

theorem safe (c : Certified D T) (lin : D.Linear) (ver : Verified D Q) (build : Build D Q n) :
    D.SafeWords (n+1) := by
  intro U V M W
  rintro ⟨B,real,path⟩
  obtain ⟨N,names⟩ := Eliminate.expanded M
  letI := numOrder N.toHeadData
  obtain ⟨_,_,R,d,h,_,_,_,_,a,mix,col⟩ := from_real c lin ver M N names real path
  exact forest_stop names a mix col.words col.lower (build _ N names R a mix d h col)

theorem iso (data : ∀ b, ∃ m n, b ≤ m ∧ ∃ (D : Decoder m) (T : BitTest (good m)) (Q : Extra m),
    Certified D T ∧ D.Linear ∧ Verified D Q ∧ Build D Q n) :
    Nonempty (R5Local.belowF ≃r Before) := by
  apply R5WCode.iso_cofinal
  intro b
  obtain ⟨m,n,le,D,_,_,c,lin,ver,w⟩ := data b
  exact ⟨m,n+1,le,D,safe c lin ver w⟩

/-- A fixed decoder for each level and each additional standard-verified test.
The interval check is included in every nonzero history. -/
noncomputable def program (Q : Extra m) : Decoder m :=
  (R5WHistory.available ((physicalAudit m).and Q)).choose

theorem fixed (Q : Extra m) (build : Build (program Q) ((physicalAudit m).and Q) n) :
    (program Q).SafeWords (n+1) := by
  obtain ⟨_,cert,lin,ver⟩ := (R5WHistory.available ((physicalAudit m).and Q)).choose_spec
  exact safe cert lin ver build
end R5WModelReview
