import R5WReselectBodyRead
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WReselectBody
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze
open R5WChanges (Live present)
open R5WCrossStep (Below Valid loaded)
open R5WTerminal (Has First Chain Inherit lenAt kid Output markHigh receive)
noncomputable section
variable {U X Y K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r t f : Old V} {z w i j : Num V} {a b : O H}
variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (m : R5WCrossStep.Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
open R5WTerminal (LocalReads Under common_scale spelling Scripts)
variable {e : R5WChart.Event P} {q : Old V}
  (keep : F.kept (view V g) a e) (issue : Issued H a q)
open R5WRebase (scope limit Common Open)
variable {I J : Type} [LinearOrder I] [LinearOrder J]
  {ord : R5WKeys.TextOrder R H I} {parts : R5WKeys.Parts H I J}
  (exactParts : R5WKeys.Complete R ord parts) (reads : R5WKeys.Reads R parts keys)
  (colors : R5WRebase.Colours R A d)

include m exactParts reads colors in
theorem opened {score : O H → Num V} {f' g' b z t : Num V}
    (h : R5WRebase.Increases R H x y score)
    (left : loc R (address R H x) = z) (right : loc R (address R H y) = t)
    (hx : col R (address R H x) < len R (word R (address R H x)))
    (hy : col R (address R H y) < len R (word R (address R H y)))
    (a : R5WRebase.Spelling R H x (B.cut F.first x) f' (R.S b) score)
    (c : R5WRebase.Spelling R H y (B.cut F.first y) g' (R.S b) score) :
    Open R A (First F g) (markHigh R H) z f' t g' b x y := by
  intro _ _ _
  have p := R5WRebase.columns_of_printed R colors h a.body c.body ord
  rw [← left,← right,R5WTerminal.First,actual_key m,actual_key m]
  exact p.open_key R exactParts reads (R5WRebase.Spelling.roots R exactParts colors h a c) hx hy

include m first run src pool keep issue exactParts reads colors

/-- 同母两格共用恒等表，两母同格共用一次选出的读名函数。 -/
theorem fromScripts (script : Scripts R B F g a q) : LocalReads R A F g a q := by
  have mom (x) (h : Mother H q x) := receive run keep issue h
  have pos := ((F.request run _ _).mp keep).1
  have high (x) (h : Mother H q x) : Under R H x a := by
    have v := (mom _ h).2.2
    rw [m.slots] at v;exact v
  have real (x) (h : Mother H q x) i (v : i < lenAt R H x) := transfer m first run src pool (mom x h) pos v
  constructor
  · intro x h i j hi hj f t vi vj eq
    have left := real _ h _ hi vi
    have right := real _ h _ hj vj
    have c : R5WRebase.Cap R (R5WFreeze.address R H x) f (limit R H x) :=
      ⟨t _ le_rfl,fun k l => by rw [t _ l.le]; exact l.asymm⟩
    obtain ⟨r,s⟩ := R5WCrossOpen.scale m first run (mom _ h).1 (high x h) le_rfl t
    exact opened m exactParts reads colors (left.inc right s s) left.atSite right.atSite
      left.real right.real (spelling left s (script x h i hi vi _ _ c)) (spelling right s (script x h j hj vj _ _ c)) vi vj eq
  intro x y hx hy i hi hj f t b w vi vj eq
  have left := real _ hx _ hi vi
  have right := real _ hy _ hj vj
  obtain ⟨r,s,u⟩ := common_scale w (high _ hx) (high _ hy)
  exact opened m exactParts reads colors (left.inc right s u) left.atSite right.atSite
    left.real right.real (spelling left s (script x hx i hi vi _ _ w.left)) (spelling right u (script y hy i hj vj _ _ w.right)) vi vj eq
end
end R5WReselectBody
