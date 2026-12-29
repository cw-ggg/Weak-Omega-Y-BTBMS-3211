import R5HighReadbackSight
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 10000
namespace R5HighReadback
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches
open R5WFreeze hiding Child Step push_load zero_load inherit_slots
open R5WCrossStep (Below Valid)
open R5WTerminal (Has Chain Inherit lenAt kid Output markHigh)
noncomputable section
variable {U K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} [LinearOrder K]
  {x y r t f : Old V} {z w i j : Num V} {a b : O H}
  {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V} {A₀ : Raw (Tests V)}
  (M : R5HighRoot.Request R H A d A₀) (keys : Keys V K)


open R5WTerminal (Under common_scale spelling)
open R5WRebase (scope limit Common Open SelfTable)
structure LocalReads (a : O H) (q : Old V) : Prop where
  self : ∀ x, Mother H q x → ∀ i j, i < lenAt R H x → j < lenAt R H x →
    ∀ f, SelfTable R H x f → Open R A (M.raw keys) (markHigh R H) (scope R H x i) f (scope R H x j) f
      (limit R H x) (kid R H a x i) (kid R H a x j)
  pair : ∀ x y, Mother H q x → Mother H q y → ∀ i, i < lenAt R H x → i < lenAt R H y →
    ∀ f h b, Common R x y a f h b → Open R A (M.raw keys) (markHigh R H) (scope R H x i) f (scope R H y i) h
      b (kid R H a x i) (kid R H a y i)


variable {q : Old V} (posA : zero H < a)
  (moms : ∀ x, Mother H q x → (M.slice keys).selected x ∧ (M.slice keys).short a x)
  (issue : Issued H a q) (domG : Graph.OnDomain (part V) q (NatPlus.wObj H))
variable {I J : Type} [LinearOrder I] [LinearOrder J]
  {ord : R5WKeys.TextOrder R H I} {parts : R5WKeys.Parts H I J}
  (exactParts : R5WKeys.Complete R ord parts) (reads : R5WKeys.Reads R parts keys)
  (colors : R5WRebase.Colours R A d)

include exactParts reads colors in
theorem opened {score : O H → Num V} {f' g' b z t : Num V}
    (h : R5WRebase.Increases R H x y score)
    (left : loc R (address R H x) = z) (right : loc R (address R H y) = t)
    (hx : col R (address R H x) < len R (word R (address R H x)))
    (hy : col R (address R H y) < len R (word R (address R H y)))
    (a : R5WRebase.Spelling R H x (M.cut x) f' (R.S b) score)
    (c : R5WRebase.Spelling R H y (M.cut y) g' (R.S b) score) :
    Open R A (M.raw keys) (markHigh R H) z f' t g' b x y := by
  intro _ _ _
  have p := R5WRebase.columns_of_printed R colors h a.body c.body ord
  rw [← left,← right]
  exact p.open_key R exactParts reads (R5WRebase.Spelling.roots R exactParts colors h a c) hx hy

include posA moms exactParts reads colors

/-- 同母两格共用恒等表，两母同格共用一次选出的读名函数。 -/
theorem fromScripts (script : Scripts M keys a q) : LocalReads M keys a q := by
  have mom (x) (h : Mother H q x) := moms x h
  have pos := posA
  have high (x) (h : Mother H q x) : Under R H x a := by
    have v := (mom _ h).2.2
    exact v
  have real (x) (h : Mother H q x) i (v : i < lenAt R H x) := transfer M keys (mom x h) pos v
  constructor
  · intro x h i j hi hj f t vi vj eq
    have left := real _ h _ hi vi
    have right := real _ h _ hj vj
    have c : R5WRebase.Cap R (R5WFreeze.address R H x) f (limit R H x) :=
      ⟨t _ le_rfl,fun k l => by rw [t _ l.le]; exact l.asymm⟩
    obtain ⟨r,s⟩ := scale M keys (mom _ h).1 (high x h) le_rfl t
    exact opened M keys exactParts reads colors (left.inc right s s) left.atSite right.atSite
      left.real right.real (spelling left s (script x h i hi vi _ _ c)) (spelling right s (script x h j hj vj _ _ c)) vi vj eq
  intro x y hx hy i hi hj f t b w vi vj eq
  have left := real _ hx _ hi vi
  have right := real _ hy _ hj vj
  obtain ⟨r,s,u⟩ := common_scale w (high _ hx) (high _ hy)
  exact opened M keys exactParts reads colors (left.inc right s u) left.atSite right.atSite
    left.real right.real (spelling left s (script x hx i hi vi _ _ w.left)) (spelling right u (script y hy i hj vj _ _ w.right)) vi vj eq

end
end R5HighReadback
