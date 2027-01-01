import R5ZCantorLiftTowerScreen
import R5ZHZYScr
/-! The actual decreasing column and its selected pool survive in each obstruction. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5ZTowerChallenge
open R5Z.Cantor.Queries.LiftRun.Tower (countermodels)
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R4Forest R5WDescent R5WModelReview R5WPool R5WBranches R5ZHZYCover
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5ZHZYScr (screen)
open R5ZFullPairRank (target)
open R5ZYLiftPosition (b)
noncomputable section

structure Challenge (k j : ℕ) where
  U : Type
  V : ℕ → U → U → Prop
  M : Bare.Ground V
  global : Bare.Global M.toHeadData (k+2)
  names : BareRun.Named M.toHeadData
  [zero : Zero (Num V)]
  R : letI := numOrder M.toHeadData; RawModel (Tests V)
  h : letI := numOrder M.toHeadData; KeyDecode.Numbers R.toRaw
  mix : letI := numOrder M.toHeadData; NatPlus.Mixed M.toHeadData R.toRaw
  d : Num V → Num V
  t : Num V → Num V
  col : letI := numOrder M.toHeadData; Column R M.toHeadData decoder tests d t
  pass : ∀ i, (screen (k+1) j).pass (Tests V) (d i)

variable {k j : ℕ}

theorem challenges (h : ¬ R5Translator.EqualRank (b (k+2)) (target k true)) :
    ∃ i, ∀ j ≥ i, Nonempty (Challenge k j) := by
  obtain ⟨i,c⟩ := countermodels h
  refine ⟨i,fun j l => ?_⟩
  obtain ⟨U,V,M,g,n,p⟩ := c j l (screen (k+1) j) R5ZHZYScr.earlier
  letI := numOrder M.toHeadData
  obtain ⟨z,R,d,t,a,b,u,v⟩ := p
  exact ⟨@Challenge.mk k j U V M g n z R a b d t u v⟩

namespace Challenge
variable (C : Challenge k j)
local notation "H₀" => C.M.toHeadData
local instance : LinearOrder (Num C.V) := numOrder H₀
local instance : Zero (Num C.V) := C.zero

theorem profile (i) : R5WKeys.Profile C.R (C.d i) := by
  obtain ⟨_,_,_,_,_,more⟩ := R5WLinkPrices.checked_layers C.R C.names C.col.book.finalCheck
    C.col.words C.col.earlier
  exact (more i).2.2.1

theorem unbounded : ∀ x, ∃ i, x ≤ C.d i :=
  R5WMixedRows.unbounded C.R C.names C.col.words C.col.earlier

theorem physical (i) : R5ZHZYScr.Check (k+1) j C.R (C.d i) :=
  (R5ZHZYScr.pass C.R _).mp (C.pass i)

structure Selection where
  src : Source C.R decoder C.d
  laws : R5WMixed.RowLaws C.R decoder C.d
  L : Type
  [order : LinearOrder L]
  key : Old C.V → L
  p : Ranking H₀
  cmp : Compares H₀ C.R decoder C.d key
  price : R5WCrossSize.Priced C.R H₀ p
  u : Num C.V → Old C.V
  seed : R5WFreeze.Seed C.R H₀ decoder u
  ad : Admissible H₀ u
  mem : ∀ i, R5WBlocks.member H₀ C.R C.d (u i)
  D : letI := numBot (H := H₀) C.h; Tails (Num C.V) (Old C.V)
  adm : letI := numBot (H := H₀) C.h; D.admissible = Admissible H₀
  shift : letI := numBot (H := H₀) C.h; D.shift = (PA.numbers C.R.toRaw).plus
  selected : letI := numBot (H := H₀) C.h
             ∀ i, (R5WBlocks.pool C.R C.d H₀ key p).selected D (u i)

theorem selection : Nonempty C.Selection := by
  obtain ⟨_,_,src,laws,_,L,o,key,p,cmp,price,⟨I⟩,_,_,_,_,u,seed,ad,mem,_,D,adm,sh,best⟩ :=
    Pool.input C.R C.names cert verify C.col.words C.col.marks C.col.earlier C.h C.mix
  letI := numBot (H := H₀) C.h
  exact ⟨@Selection.mk _ _ C src laws L o key p cmp price u seed ad mem D adm sh (best.selected I.size)⟩
end Challenge
end
end R5ZTowerChallenge
