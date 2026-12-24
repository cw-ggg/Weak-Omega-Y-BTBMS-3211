import R5WTerminalReach
import R5WRebase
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
open R5WRebase (scope limit SelfTable Common Open)
variable {I J : Type} [LinearOrder I] [LinearOrder J]
  {ord : R5WKeys.TextOrder R H I} {parts : R5WKeys.Parts H I J}
  (exactParts : R5WKeys.Complete R ord parts) (reads : R5WKeys.Reads R parts keys)
  (fall : ∀ i j, i < j → Earlier R (d j) (d i)) (app : R5WRebase.Append R)
  (colors : R5WRebase.Colours R A d) (dec : R5WRebase.Decodes R A d)

include run keep in
theorem use (q) (v : Issued H a q) (h : Graph.OnDomain (part V) q (NatPlus.wObj H))
    (i r) (p : At H q i r) : (origin R names ad).request F g a r :=
  (origin R names ad).ad F (R5WChanges.retained run keep (F.bottom e)) run q v h i r p

structure LocalReads (R : RawModel (Tests V)) (A : R5WCode.Decoder k) (F : Setup C H n K (O H))
    (g : U) (a : O H) (q : Old V) : Prop where
  self : ∀ x, Mother H q x → ∀ i j, i < lenAt R H x → j < lenAt R H x →
    ∀ f, SelfTable R H x f → Open R A (First F g) (markHigh R H) (scope R H x i) f (scope R H x j) f
      (limit R H x) (kid R H a x i) (kid R H a x j)
  pair : ∀ x y, Mother H q x → Mother H q y → ∀ i, i < lenAt R H x → i < lenAt R H y →
    ∀ f h b, Common R x y a f h b → Open R A (First F g) (markHigh R H) (scope R H x i) f (scope R H y i) h
      b (kid R H a x i) (kid R H a y i)

include m first run src pool keep issue cmp price exactParts reads fall app colors dec in
theorem rows (done : ∀ x, Mother H q x → R5WKeys.lengthAt R H x ≤ B.cut e x)
    (child : LocalReads R A F g a q) :
    R5WRebase.Reads R A (R5WFreeze.address R H) (Mother H q)
      (fun r j => R5WRead.letter (First F g) (R5WBlocks.pool R d H key p) (First F g).name
        (markHigh R H) (kid R H a r j)) (F.actual (view V g) e).key := by
  have sight := fun x (h : Mother H q x) i (v : i < lenAt R H x) => point m first run src pool a
    (receive run keep issue h) ((F.request run _ _).mp keep).1 v
  refine R5WRebase.actual_reads m first run src pool fall keep issue exactParts reads app colors done cmp
    ?_ ?_ child.self child.pair dec
  · intro x h i v;unfold scope;rw [← (sight x h i v).2.1];exact (sight x h i v).1
  intro x h i v eq
  rcases paid m first run src pool cmp price keep issue h v with ⟨_,t,l,_⟩|⟨w,_⟩|⟨u,_⟩
  · exact ⟨_,(sight x h i v).2.1,t,l⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,u⟩ := w
    exact (WithBot.bot_ne_coe (eq.symm.trans u)).elim
  exact (WithBot.bot_ne_coe (eq.symm.trans u)).elim

section
variable {M : Thin.Model true (n+1) V} {P' : R5WChart.Source M.toHeadData n X}
  {D' : Five M.toHeadData (n+2)} {B' : R5WChart.Scan P' D'} {C' : Events V (R5WChart.Event P')}
  {S : Setup C' M.toHeadData n K (O M.toHeadData)} {names' : BareRun.Named M.toHeadData}
  {ad' : Admissible M.toHeadData u}

theorem selected (m : Matches R names' ad' B' keys S) (run : S.run g)
    (tr : R5WChoose.Traces M (S.actual (view V g)) S.p) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) S.h
    ∀ t, S.picked (view V g) S.first t → (First S g).selected S.D t := by
  have sizes := R5WFreeze.size m (view V g)
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) S.h
  obtain ⟨b,_,_,_,low⟩ := (S.table g).first S.h S.D S.adm
  rw [S.taken (β := b) run low]
  exact R5WChoose.selected S.names S.h (S.table g) tr sizes S.D S.adm b _ _
end
end
end R5WTerminal
