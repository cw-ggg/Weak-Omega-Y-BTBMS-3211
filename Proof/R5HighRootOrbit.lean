import R5HighRootZero

/-! 由最小坏列图直接读出贪心命中。任意局部证书若有分歧，可在两个旧图间取首个分歧。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5HighRoot
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R4Forest R5WDescent R5WChoose R5HighCuts BoundedDef HullTriangle
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V} [LinearOrder K]

theorem orbit (P : Inputs H) (F : Fibre H K S) (a : Label H) (d : Num V → Old V) :
    letI := numOrder H
    letI := numBot (H:=H) P.h
    Best F P.D P.p.rank a d → ∀ i y, (greedy P.D P.p F a).Reach H P.A i y ↔ d i = y := by
  letI := numOrder H
  letI := numBot (H:=H) P.h
  intro best
  let M := greedy P.D P.p F a
  have ad := best.valid.1
  rw [P.adm] at ad
  obtain ⟨g,_,eq⟩ := ad
  have bad (i) : F.bad P.D a (d i) := by
    refine ⟨d ∘ P.D.shift i,⟨P.D.closed best.valid.1 _,fun j => best.valid.2.1 _,
      best.valid.2.2.comp_strictMono (P.D.mono _)⟩,?_⟩
    exact congrArg d (P.D.first i)
  have root : M.root (d P.A.zero) := ⟨bad _,fun y b => best.min _ _ b fun _ l => (not_lt_bot l).elim⟩
  have step (i) : M.step (d i) (d (P.A.S i)) := by
    refine ⟨⟨bad _,best.valid.2.2 (P.h.step i)⟩,?_⟩
    rintro y ⟨b,l⟩
    refine best.min _ _ b fun j h => ?_
    rcases ((P.h.lt_succ i j).mp h).lt_or_eq with lt|rfl
    · exact l.trans (best.valid.2.2 lt)
    exact l
  have trail : M.Trail H P.A g := by
    intro i y e
    rw [← (eq _ _).mp e]
    constructor
    · rintro rfl;exact root
    rintro j rfl
    exact ⟨_,(eq _ _).mpr rfl,step _⟩
  intro i y
  refine ⟨?_,fun e => ⟨g,trail,(eq _ _).mpr e⟩⟩
  rintro ⟨t,w,e⟩
  by_contra ne
  let Q := fun i => ∃ y, At H t i y ∧ ¬At H g i y
  have low : Def V {nat} Q := by
    refine exOld H ?_
    intro Y Δ π m x h
    have j := m.term (show Term {nat} (nat (V:=V)) from .inl rfl)
    exact (at_def H (g:=fun _ => t) (j:=π) (r:=x) (Term.const _) j h).and
      (at_def H (g:=fun _ => g) (j:=π) (r:=x) (Term.const _) j h).neg
  obtain ⟨j,⟨x,atX,miss⟩,min⟩ := leastNum H low ⟨i,y,e,mt (eq _ _).mp ne⟩
  apply miss
  apply (eq _ _).mpr
  apply P.p.injective
  rcases P.h.pred j with rfl|⟨k,rfl⟩
  · have h := (w _ _ atX).1 rfl
    exact le_antisymm (root.2 _ h.1) (h.2 _ root.1)
  obtain ⟨z,m,l⟩ := (w _ _ atX).2 k rfl
  have atZ : At H g k z := of_not_not fun n => min k (P.h.step k) ⟨z,m,n⟩
  rw [← (eq _ _).mp atZ] at l
  exact le_antisymm ((step k).2 _ l.1) (l.2 _ (step k).1)

namespace Request
variable [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {m : Nat} {D : R5WCode.Decoder m} {d : Num V → Num V} {A₀ : Raw (Tests V)}
  (X : Request R H D d A₀) (k : R5WFreeze.Keys V K)
  {I J : Type} [LinearOrder I] [LinearOrder J]
  {ord : R5WKeys.TextOrder R H I} {s : R5WKeys.Parts H I J}
  (ch : R5WKeys.Checked R D) (cp : R5WKeys.Complete R ord s) (rd : R5WKeys.Reads R s k)
  (key : R5WFreeze.Safe.LocalKey H k)
include ch cp rd key

theorem initial :
    let F := X.raw k
    let P := X.inputs
    let f := X.slice k
    letI := numOrder H
    letI := numBot (H:=H) P.h
    ∃ v, Best F P.D P.p.rank ↑(zero H) v ∧
      (∀ i x, (greedy P.D P.p F ↑(zero H)).Reach H P.A i x ↔ v i = x) ∧
      (∀ x, f.seed x ↔ ∃ i, v i = x) ∧
      (∀ x, f.selected x ∧ F.name x = ↑(zero H) ↔ ∃ i, v i = x) ∧
      ∀ x, f.seed x → F.selected P.D x := by
  obtain ⟨v,best⟩ := X.zero_best k ch cp rd key
  intro F P f
  letI := numOrder H
  letI := numBot (H:=H) P.h
  have reach := orbit P F ↑(zero H) v best
  have seen (x) : f.seed x ↔ ∃ i, v i = x := exists_congr fun i => reach i x
  refine ⟨v,best,reach,seen,fun x => ?_,fun x h => ?_⟩
  · rw [← seen]
    constructor
    · rintro ⟨h|⟨a,_,h⟩,e⟩
      · exact h
      obtain rfl : a = zero H := WithBot.coe_injective ((P.name h).symm.trans e)
      exact h
    exact fun h => ⟨.inl h,P.name h⟩
  obtain ⟨i,rfl⟩ := (seen x).mp h
  exact best.selected P.p.sizeFirst i
end Request
end
end R5HighRoot
