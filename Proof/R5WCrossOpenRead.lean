import R5WCrossOpenPath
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
variable {Q : R5WHistory.Extra k} {c : Num V → Num V}
  (book : R5WHistory.Book R H A Q d c) (old : Admissible H (OldInduction.old H ∘ d))
  (fall : ∀ i j, i < j → Earlier R (d j) (d i)) (tested : ∀ i, Check R A (d i))
  {v p l : Num V}
include names src old fall book tested

omit m first run in
theorem applies {b n j i r : Num V} (s f : Num V) (w : Walk R (d b) v n) :
    Price R A s v n i j r l p f := by
  let z := R.pair (R.pair (R.pair s v) (R.pair n i)) (R.pair (R.pair j r) (R.pair (R.pair l p) f))
  obtain ⟨a,u⟩ := R5WMixedRows.unbounded R names old fall (max z (c b))
  have e : R5WMixedRows.terminal R k (c b) = d b := (book.finish b).2
  have t := tested a (c b) ((lt_next R).mpr (max_le_iff.mp u).2)
  rw [e] at t
  have q := t (R5WRebase.nonzero src fall b) z ((lt_next R).mpr (max_le_iff.mp u).1)
  simp only [Test,z,R.left_pair,R.right_pair] at q
  exact q w

include pool in
theorem paid (pick : F.picked (view V g) F.first x) (chain : Chain H x t)
    (ld : Load R H t q h) (load : Load R H x z f) (step : Below R z w) (down : Below R q w)
    (high : phys R z < R5WBranches.base R w) (par : Parent R (head R w) R.zero (phys R z))
    (reply : Reply R (head R w) p) (lo : p < phys R z) (low : p < phys R q)
    (table : ∀ i ≤ phys R w, get R l i = i) :
    R5WRebase.PaidLT R A (loc R w) l (loc R q) l (R.S (phys R w)) := by
  obtain ⟨bare,second⟩ := reply.resolve_right (fun u => lo.ne (first_eq R u.2 par))
  obtain ⟨_,a,_,eq,_⟩ := layer_of m first run src pool pick load
  have source := step.2.2.1.symm.trans eq
  obtain ⟨v,wlk,agree,u,b⟩ := Valid.walk R down.2.1
  have inspect := src.inspect a
  obtain ⟨s,ls,att,fl⟩ := stack R (source.symm ▸ inspect) wlk
  have att' := att
  rw [← u,← b] at att'
  rw [source,← b] at ls
  have bound : phys R w < len R s := by rw [att'.1];exact shift_strict R _ down.2.1.2.1
  have simple := (src.simple a).simple ls bound
  have ok := ((inspect.layer ls).2 _ bound (base_le R _ _)).1.2.1
  have path' := path m first run pick chain ld load step down ok simple (fun _ => rows R wlk agree att' fl)
  have early := prefix_below m first run pick chain ld load
  have lt : phys R q < R5WBranches.base R w := early.elim (fun e => e.symm ▸ high)
    (fun a => (Below.lt R a).trans high)
  have deep := down.2.2.2.resolve_left fun flat => lt.not_ge (flat.1.2.2.2 ▸ base_le R _ _)
  obtain ⟨gate',y,e⟩ := prior_site R wlk agree down deep
  have left := point_eq R (v := v) u b
  have right := point_eq R (v := v) y e
  rw [source] at wlk
  have a := applies (names := names) src book old fall tested (i := depth R q) (j := col R w) (r := col R q)
    (l := phys R z) (p := p) s l wlk fl att deep.1 gate'
  rw [← show word R w = line R v (depth R w) from u,left.1,right.1,left.2,right.2] at a
  exact a down.2.1.2.1 par second bare low path' (fun i h => table _ h.le)
end
end R5WCrossOpen
