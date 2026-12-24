import R5WTerminalScript
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WTerminal
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze
open R5WChanges (Live present shortest same_step earlier_head)
noncomputable section
variable {U X Y K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r t f : Old V} {z w i j : Num V} {a b : O H}
variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (m : Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
variable {L : Type} [LinearOrder L] {key : Old V → L} {p p' : Ranking H} {e : R5WChart.Event P} {q : Old V}
  (cmp : Compares H R A d key) (price : Priced H R p) (cost : F.p = rank R names p')
  (keep : F.kept (view V g) a e) (issue : Issued H a q)
open R5WRebase (scope limit Common Open)
variable {I J : Type} [LinearOrder I] [LinearOrder J]
  {ord : R5WKeys.TextOrder R H I} {parts : R5WKeys.Parts H I J}
  (exactParts : R5WKeys.Complete R ord parts) (reads : R5WKeys.Reads R parts keys)
  (colors : R5WRebase.Colours R A d)

/-- Read a single actual open child, at every table allowed for its mother. -/
def Scripts (R : RawModel (Tests V)) (B : R5WChart.Scan P D) (F : Setup C H n K (O H))
    (g : U) (a : O H) (q : Old V) :=
  ∀ x, Mother H q x → ∀ i, i < lenAt R H x →
    let y := kid R H a x i
    (First F g).name y ≠ ⊥ → ∀ f b, R5WRebase.Cap R (R5WFreeze.address R H x) f b →
      Script R H y (B.cut F.first y) f (R.S b)

include m first run src pool keep issue exactParts reads colors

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
    obtain ⟨r,s⟩ := self_scale m first run (mom _ h).1 (high x h) t
    exact R5WRebase.from_spelling R (flag := markHigh R H) exactParts colors (left.inc right s s) m reads left.atSite right.atSite
      left.real right.real (spelling left s (script x h i hi vi _ _ c)) (spelling right s (script x h j hj vj _ _ c)) vi vj eq
  intro x y hx hy i hi hj f t b w vi vj eq
  have left := real _ hx _ hi vi
  have right := real _ hy _ hj vj
  obtain ⟨r,s,u⟩ := common_scale w (high _ hx) (high _ hy)
  exact R5WRebase.from_spelling R (flag := markHigh R H) exactParts colors (left.inc right s u) m reads left.atSite right.atSite
    left.real right.real (spelling left s (script x hx i hi vi _ _ w.left)) (spelling right u (script y hy i hj vj _ _ w.right)) vi vj eq
end
end R5WTerminal
