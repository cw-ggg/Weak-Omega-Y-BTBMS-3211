import R5WCrossOpenKey
import R5WCrossSizeCell
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WCrossOpen
open OneY.PairPTO.ACA R5WInternal R5WBlocks R5WPool R5WBranches R5WFreeze R5WCrossStep
open R5WHistory (Attached Listed Reaches Correct once Simple Parent)
noncomputable section
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WTerminal (Chain)
variable {U X K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r t f h : Old V} {z w i j s q : Num V} {a b : O H}
variable (m : R5WCrossStep.Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
include m first run
variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
open R5WTerminal (Transfer spelling)
open R5WChanges (Live present)
open R5WRebase (limit)
variable {Y L : Type} [LinearOrder Y] [LinearOrder L] {T : R5KProgram.BitTest (good k)}
  {ord : R5WKeys.TextOrder R H Y} {parts : R5WKeys.Parts H Y L}
  (full : R5WKeys.Complete R ord parts) (read : R5WKeys.Reads R parts keys)
  {Q : R5WHistory.Extra k} {c : Num V → Num V}
  (cert : Certified A T) (book : R5WHistory.Book R H A (checks A Q) d c)
  (old : Admissible H (OldInduction.old H ∘ d)) (fall : ∀ i j, i < j → Earlier R (d j) (d i))
  {p : Num V}
include src pool full read cert book old fall
open R5WLetterRows (Frame Store)
open R5WTerminal (CopyAt)
variable {v e : Num V}
/-- 开格取签发证明给的同一已选发送者。 -/
theorem open_cell {q : Ranking H} (cost : F.p = R5WCrossSize.rank R names q)
    (pick : F.picked (view V g) F.first x) (l : Load R H x z f)
    (hi : i < len R (head R z)) (a : Frame R z i v)
    (hj : j < R5WLetterRows.count R (R5WLetterRows.input R z i v e))
    (reply : Reply R (get R (height R z i) (R5WLetterRows.pos R (R5WLetterRows.input R z i v e) j)) p)
    (lt : p < phys R z)
    (out : Store R H x (numeral H (R5WLetterRows.child R (R5WLetterRows.input R z i v e) j)) y) :
    let w := R5WLetterRows.child R (R5WLetterRows.input R z i v e) j
    let Z := F.raw F.first
    Live F g y ∧ Z.member y ∧ ∃ b t v h, Slot R H x p b ∧ Chain H x t ∧ F.picked (view V g) F.first t ∧
      Load R H t v h ∧ Load R H y w h ∧ Below R v w ∧ CopyAt H t (numeral H w) y ∧
      Z.name t = ↑b ∧ Z.name y = ↑b ∧ Z.key y < Z.key t ∧ Z.size y < Z.size t := by
  intro w Z
  have live := (stored m first run src pool pick l hi a hj reply lt out).1
  obtain ⟨mem,b,t,r,h,s,chain,sel,ld,ly,down,cp,tag,tag',size⟩ :=
    R5WCrossSize.open_cell m first run src pool cost pick l hi a hj reply lt out
  refine ⟨live,mem,b,t,r,h,s,chain,sel,ld,ly,down,cp,tag,tag',?_,size⟩
  have root := R5WLetterRows.atRoot R hj
  have val := (layer_of m first run src pool pick l).1
  have step : Below R z w := frame_below R val a e root.2.1
  have locEq : loc R w = site R (height R z i) (R.S (phys R z))
      (R5WLetterRows.pos R (R5WLetterRows.input R z i v e) j) := a.loc R val.1 _ _
  have hd : head R w = get R (height R z i) (R5WLetterRows.pos R (R5WLetterRows.input R z i v e) j) := by
    rw [head,word,col,locEq,layer,site,R.left_pair,R.left_pair,R.right_pair]
  have high : phys R z < R5WBranches.base R w := by
    rw [R5WBranches.base,locEq,bottom,site,R.left_pair,R.right_pair,R5WBlocks.lt_next]
  exact key_lt m first run src pool full read cert book old fall pick l sel chain ld live ly
    step down high (by rw [hd];exact root.2.2) (by rw [hd];exact reply) lt
end
end R5WCrossOpen
