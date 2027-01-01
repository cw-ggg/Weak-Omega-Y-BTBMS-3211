import R5ZCantorHeadNative
import R5ZCantorSevenLimit
/-! Only the value of each finite head procedure on its least input matters
    in the strict row-25 interval, even for nonempty tails. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Cantor.Queries.Seven
open Heads (Forward Backward letterY letterB fromY fromBT)
open R5ZHeadWF (bFace yFace)
open R5ZRenameBT (least)
open R5ZSiteMin (SY SB HY HB)
open Weak (Word)
open BTBMS (Forest)
open R5Translator (EqualRank)
open Site
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open Roots (raw)
variable {g : Forward} {j : Backward}

theorem on_least (l : g [4] = some least) (r : j least = some [4]) :
    Pair weak Y HY ordinary B HB (yFace.alphabet bFace g) (bFace.alphabet yFace j) := by
  have a : yFace.dense [4] = some [4] :=
    Heads.weak_model.law.identity _ R5ZSiteMin.realY.1 _ (by
      change ∀ x ∈ weak.support [4], _;rw [emptyY];simp)
  have b : bFace.dense least = some least :=
    Heads.ordinary_model.law.identity _ R5ZSiteMin.realB.1 _ (by
      change ∀ x ∈ ordinary.support least, _;rw [emptyB];simp)
  have y (f : Word → Option Forest) : weak.applyBlock (yFace.alphabet bFace g) f [4] = some least := by
    rw [applyBlock,emptyY,List.mapM_nil,Option.pure_def,Option.bind_some,Face.alphabet,a,Option.bind_some,l,Option.bind_some]
    apply Heads.ordinary_model.law.identity _ R5ZSiteMin.realB.1
    change ∀ x ∈ ordinary.support least, _;rw [emptyB];simp
  have z (f : Forest → Option Word) : ordinary.applyBlock (bFace.alphabet yFace j) f least = some [4] := by
    rw [applyBlock,emptyB,List.mapM_nil,Option.pure_def,Option.bind_some,Face.alphabet,b,Option.bind_some,r,Option.bind_some]
    apply Heads.weak_model.law.identity _ R5ZSiteMin.realY.1
    change ∀ x ∈ weak.support [4], _;rw [emptyY];simp
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨_,rfl⟩ f _
    exact ⟨_,y f,R5ZSiteMin.realB,by rw [emptyB];simp⟩
  · rintro _ _ ⟨_,rfl⟩ ⟨_,rfl⟩ h
    exact (lt_irrefl _ h).elim
  · rintro _ ⟨_,rfl⟩ f _
    exact ⟨_,z f,R5ZSiteMin.realY,by rw [emptyY];simp⟩
  · rintro _ _ ⟨_,rfl⟩ ⟨_,rfl⟩ h
    exact (lt_irrefl _ h).elim
  rintro _ ⟨_,rfl⟩ f _ x e k _
  obtain rfl := Option.some.inj (e.symm.trans (y f))
  exact z k

theorem subpair (l : g [4] = some least) (r : j least = some [4]) :
    Pair weak Y SY ordinary B SB (letterY g) (letterB j) :=
  Site.pair R5ZSiteMin.sourceY R5ZSiteMin.sourceB R5ZSiteMin.supportY R5ZSiteMin.supportB
    R5ZSiteMin.graftB weak_empty R5ZSiteMin.graftY ordinary_empty (on_least l r)

theorem always (l : g [4] = some least) (r : j least = some [4]) {x : Word} {y : Forest}
    (h : program.toOrdinary x = some y) : fromY g x = some y ∧ fromBT g j y = some x := by
  obtain ⟨s,rfl,v⟩ := necessary h
  obtain ⟨t,e,_,i,o⟩ := (subpair l r).cut_checkY ycut bcut s v
  have k := (forward _ _).mpr ⟨⟨s,t,rfl,rfl,i⟩,((forward _ _).mp h).2⟩
  obtain rfl := Option.some.inj (h.symm.trans k)
  exact ⟨e,o⟩
end R5Z.Cantor.Queries.Seven
