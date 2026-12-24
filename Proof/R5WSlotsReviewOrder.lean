import R5WLetterMinPairs

/-! 不预设槽的最小元。在一个实际旧集上，首差关系可以直接驱动旧轨道。 -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5WSlotsReview
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WKeys
open HeadClock R5WDescent R5WPrices R5WChanges R5WJoin R5WLetterMin
open R5WGoodPart (Used NoLetters)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {n : ℕ} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  {D : R5WCode.Decoder n} {Q : R5WHistory.Extra n} (X : Request M R D Q A₀)
  (i : Fin (n+1))
local notation "H₀" => M.toHeadData

/-- 从大到小。允许读入任意物理表示，实际性在旧集上验证。 -/
def Step (x y : Old V) := ∃ z w : Point V, X.letters.code (letter X i z) = x ∧
  X.letters.code (letter X i w) = y ∧ Diff (stream R H₀ (n-i.val) w) (stream R H₀ (n-i.val) z)

theorem step_def : Def H₀ (up {old} old) (fun z => Step X i z.1 z.2) := by
  refine existsPoint ?_
  intro Y Δ π m r a j b
  refine existsPoint ?_
  intro Z Θ ρ u s c k d
  have t : Term H₀ {old} (old (V := V)) := .inl rfl
  have e := X.letters.read (n-i.val) (r := r ∘ ρ) (y := Prod.fst ∘ π ∘ ρ) (u.term a)
    (Eval.number _ (a := j ∘ ρ) (u.term b)) (u.term (m.term (t.fst _)))
  have f := X.letters.read (n-i.val) (r := s) (y := Prod.snd ∘ π ∘ ρ) c
    (Eval.number _ (a := k) d) (u.term (m.term (Term.snd H₀ _ _)))
  exact e.and (f.and (PairTest.first R X.names
    (s := fun x => stream R H₀ (n-i.val) (s x,k x))
    (t := fun x => stream R H₀ (n-i.val) (r (ρ x),j (ρ x)))
    (R5WLetterMin.pair R X.names (n-i.val) (r := s) (a := k) (s := r ∘ ρ) (b := j ∘ ρ)
      c d (u.term a) (u.term b))))

theorem step_trans {x y z} (p : Step X i x y) (q : Step X i y z) : Step X i x z := by
  obtain ⟨a,b,rfl,rfl,u⟩ := p
  obtain ⟨c,d,e,rfl,v⟩ := q
  rw [← decode X i b,← decode X i a] at u
  rw [← decode X i d,← decode X i c,X.letters.inj e] at v
  exact ⟨a,d,rfl,rfl,by rw [← decode X i d,← decode X i a];exact diff_trans v u⟩

theorem step_iff {a b} (p : Used X.audit i a) (q : Used X.audit i b) :
    Step X i (X.letters.code a) (X.letters.code b) ↔ b < a := by
  constructor
  · rintro ⟨z,w,e,f,l⟩
    rw [← decode X i w,← decode X i z,X.letters.inj e,X.letters.inj f] at l
    by_contra! h
    rcases h.eq_or_lt with rfl|h
    · exact diff_irrefl _ l
    exact diff_irrefl _ (diff_trans l (earlier X i p q h))
  intro l
  obtain ⟨z,j,_,_,u⟩ := origin X i p
  obtain ⟨w,k,_,_,v⟩ := origin X i q
  exact ⟨_,_,congrArg _ u,congrArg _ v,by
    rw [← decode X i (w.val.1,k),← decode X i (z.val.1,j),u,v]; exact earlier X i q p l⟩

/-- 任一实际非空旧集若无最小项，则同一旧集内有一张全内数域的严格下降旧图。 -/
theorem descend (s : Old V) (all : Actual X i s) (ne : ∃ z, Mem (part V) z s)
    (fail : ¬ Minimum X s) : ∃ v : Num V → X.C, Admissible H₀ (X.letters.code ∘ v) ∧
      (∀ k, Member X s (v k)) ∧ ∀ j k, smallLt H₀ j k → v k < v j := by
  have move (x) (m : Mem (part V) x s) : ∃ y, Mem (part V) y s ∧ Step X i x y := by
    obtain ⟨a,p,rfl⟩ := all _ m
    by_contra h
    exact fail ⟨a,m,fun b q => le_of_not_gt fun l =>
      h ⟨_,q,(step_iff X i p (actual_of X i s all q)).mpr l⟩⟩
  obtain ⟨d,g,r,l⟩ := R5WGoodPart.orbit X.names X.h (rank R X.names X.p) X.priority s ne
    (P := Step X i) (.ofDef (step_def X i)) (step_trans X i) move
  choose v u e using fun j => all _ (r j)
  refine ⟨v,by rwa [show X.letters.code ∘ v = d from funext e],fun k => ?_,fun j k t => ?_⟩
  · unfold Member; rw [e];exact r k
  apply (step_iff X i (u j) (u k)).mp
  rw [e,e];exact l j k t

theorem minimum (stop : NoLetters X.audit X.letters i) (s : Old V) (all : Actual X i s)
    (ne : ∃ z, Mem (part V) z s) : Minimum X s := by
  by_contra h
  obtain ⟨v,g,m,l⟩ := descend X i s all ne h
  exact stop v g l (fun j => actual_of X i s all (m j))

theorem least_iff : X.Least i ↔ NoLetters X.audit X.letters i := by
  refine ⟨X.no_letters i,fun stop _ _ s sub => minimum X i stop s ?_⟩
  intro z m
  obtain ⟨a,p,_,e⟩ := sub z m
  exact ⟨a,p,e⟩

theorem slot_least (h : X.Least i ∨ X.Decomposition i) : X.Least i := by
  rcases h with l|d
  · exact l
  exact (least_iff X i).mpr (X.slot i (.inr d)).2
end
end R5WSlotsReview
