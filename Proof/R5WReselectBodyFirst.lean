import R5WReselectBodyPay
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
open R5WTerminal (MatchKey Form local_form high_form beats_form High)
include m in
theorem firstTest (key : R5WFreeze.Safe.LocalKey H keys) (cut : Bare.Endpoint.Local.Calc H {old} (B.cut F.first)) :
    let T := F.raw F.first
    Bare.Endpoint.Local.Def H (up {old} old) (fun z => T.name z.1 = T.name z.2 ∧
      (T.name z.1 = ⊥ ∨ T.key z.1 = T.key z.2)) := by
  rw [m.table]
  have n := R5WArrivals.equal R names cut
  have t : Bare.Endpoint.Local.Term H {old} (old (V := V)) := .inl rfl
  have b := R5WFreeze.Safe.key key cut
  have a := b.comp (fun z : Old V × Old V => (z.2,z.1)) (Δ := up {old (V := V)} old) (by
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact t.fst _
    obtain rfl : j = old := hj;exact Bare.Endpoint.Local.Term.snd H _ _)
  exact n.and (((R5WFreeze.Safe.name R names cut ⊥).fst old).or ((b.neg.and a.neg).congr fun _ =>
    ⟨fun v => le_antisymm (not_lt.mp v.1) (not_lt.mp v.2),fun v => ⟨v.symm.not_lt,v.not_lt⟩⟩))

include m in
theorem equal_rule (A : R5WCode.Decoder k) (key : R5WFreeze.Safe.LocalKey H keys)
    (cut : Bare.Endpoint.Local.Calc H {old} (B.cut F.first)) :
    Nonempty (R5WRead.Rule V (MatchKey R A (F.raw F.first))) := by
  apply Form.rule H
  let Δ := ({Prod.fst,Prod.snd} : Set (Old V × Old V → Old V))
  have t : Term Δ Prod.fst := .inl (.inl rfl)
  have s : Term Δ Prod.snd := .inl (.inr rfl)
  have bot : Form V Δ (fun z => (F.raw F.first).name z.1 = ⊥) := by
    apply local_form (H := H) (P := fun x _ => (F.raw F.first).name x = ⊥)
    rw [m.table];exact (R5WFreeze.Safe.name R names cut ⊥).fst old
  have test := local_form (H := H) (P := fun x y => (F.raw F.first).name x = (F.raw F.first).name y ∧
    ((F.raw F.first).name x = ⊥ ∨ (F.raw F.first).key x = (F.raw F.first).key y)) (firstTest m key cut)
  exact (test.and ((high_form (R := R) (names := names) t).iff (high_form (names := names) s))).and
    (bot.imp ((beats_form (R := R) (A := A) (names := names) t s).neg.and (beats_form (names := names) s t).neg))

end
end R5WReselectBody

namespace R5WReselectBody
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WChoose R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze R5WCode R5KProgram
open R5WTerminal (First)
noncomputable section
variable {U X K : Type} {V : Nat → U → U → Prop}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {M : Thin.Model true (n+1) V} {P : R5WChart.Source M.toHeadData n X}
  {D : Five M.toHeadData (n+2)} {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)}
  {F : Setup C M.toHeadData n K (O M.toHeadData)} {names : BareRun.Named M.toHeadData}
  {u : Num V → Old V} {ad : Admissible M.toHeadData u} {keys : Keys V K} {g : U}
  (m : R5WCrossStep.Matches R names ad B keys F) (key : Safe.LocalKey M.toHeadData keys)
  (cut : Bare.Endpoint.Local.Calc M.toHeadData {old} (B.cut F.first))
include m key cut

theorem edge (a : Label M.toHeadData) : OnSquares M (Edge (F.raw F.first) a) := by
  rw [m.table]
  have d := (R5WCrossStep.Safe.stock R names ad).and (Safe.name R names cut a)
  apply Safe.square
  exact (d.comp Prod.snd (by rintro _ rfl;exact Bare.Endpoint.Local.Term.snd _ _ _)).and (Safe.key key cut)

/-- 用实际首表的局部边验证实选性，已选域取自本次付价执行。 -/
theorem selected (run : F.run g) (priority : OnSquares M (fun x y => F.p.rank x ≤ F.p.rank y)) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) F.h
    ∀ t, F.picked (view V g) F.first t → (First F g).selected F.D t := by
  have sizes := R5WCrossStep.size m (view V g)
  have localEdge := edge m key cut
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) F.h
  obtain ⟨β,_,_,_,low⟩ := (F.table g).first F.h F.D F.adm
  rw [F.taken (β := β) run low]
  intro t hit
  have one (a) (b : Occurs F.D F.p F.A (First F g) a t) : (First F g).selected F.D t := by
    obtain ⟨v,q,_⟩ := hit_bad F.h F.p _ _ _ F.D b
    have test : OnSquares M (Edge (First F g) a) := by
      have ok := ((F.bottom_mem _ _).mp (q.2.1 ⊥).1).2
      have name : (F.raw F.first).name (v ⊥) = a := (q.2.1 ⊥).2
      rw [name] at ok
      suffices same : Edge (First F g) a = Edge (F.raw F.first) a by rw [same];exact localEdge a
      funext x y
      apply propext
      unfold Edge R5WTerminal.First
      refine and_congr_left' (and_congr_left fun l => ?_)
      rw [F.bottom_mem]
      have eq : (F.raw F.first).name y = a := l
      rw [eq];exact and_iff_left ok
    have w := Sheet.fixed ((F.table g).pool a)
    obtain ⟨d,read,opt⟩ := w.schedule F.names F.h F.p F.D F.adm
    obtain ⟨r,_,step,best⟩ := opt F.first ⟨v,q⟩
    have ev : Eval V {nat} old (d F.first) := read.read (g := fun _ => F.first) (n := id) (Term.const _) (.inl rfl)
    have adm := compress F.names F.h F.p (bad_edges M F.names F.h w F.first test F.D F.adm) priority ev step
    obtain ⟨j,f⟩ := b
    rw [← (r j t).mp f]
    exact (best adm).selected (sizes F.first) j
  exact hit.elim (one _) fun ⟨_,_,b⟩ => one _ b
end
end R5WReselectBody
