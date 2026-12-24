import R5WRespellJoint

/- 首切的已选性只取首切的局部比较，无须假设任意事件均有追踪表。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5WRespell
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
  (m : Matches R names ad B keys F) (key : Safe.LocalKey M.toHeadData keys)
  (cut : Bare.Endpoint.Local.Calc M.toHeadData {old} (B.cut F.first))
include m key cut

theorem edge (a : Label M.toHeadData) : OnSquares M (Edge (F.raw F.first) a) := by
  rw [m.table]
  have d := (Safe.stock R names ad).and (Safe.name R names cut a)
  apply Safe.square
  exact (d.comp Prod.snd (by rintro _ rfl;exact Bare.Endpoint.Local.Term.snd _ _ _)).and (Safe.key key cut)

theorem selected (run : F.run g) (priority : OnSquares M (fun x y => F.p.rank x ≤ F.p.rank y)) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) F.h
    ∀ t, F.picked (view V g) F.first t → (First F g).selected F.D t := by
  have sizes := R5WFreeze.size m (view V g)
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
end R5WRespell
