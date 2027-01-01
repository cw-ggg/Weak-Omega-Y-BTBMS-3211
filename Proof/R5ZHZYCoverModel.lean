import R5ZHZYCoverOld
/-! 在 Bare.Ground 中由一个反例读取实际旧历史、附加检查和全部成对下降。 -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace R5ZHZYCover
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second
open R5WModelReview R5WHistory R5WInternal R5WCode R5WReselectReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ}

open Bare TestExtension Levels Formula in
theorem original_plus (n : ℕ) : TestExtension.Original (Bare.plusAx n) := by
  have r : TestExtension.Original (Levels.rows Truth.checks) :=
    (TestExtension.history Truth.checks).2.2.2.1
  simp [plusAx,tag,TestExtension.numeral,Index.times,TestExtension.op,strict,anchor,
    strictClean,strictTotal,joined,ordSet,transSet,Formula.all,Formula.imp,iffF,alt,
    bel,TestExtension.Original,TestExtension.atRow,Levels.triple,TestExtension.pair,r]

theorem named (M : Bare.Ground V) (g : Bare.Global M.toHeadData n) :
    ∃ K : Bare.Ground (TestExtension.extend M.toHeadData),
      BareRun.Named K.toHeadData ∧ Bare.Global K.toHeadData n := by
  obtain ⟨H,a⟩ := Bare.named M.toHeadData
  have w : H.omega = M.omega := (M.nameOmega _).mp ((H.nameOmega _).mpr rfl)
  have e : H.height = M.height := (M.nameHeight _).mp ((H.nameHeight _).mpr rfl)
  let K : Bare.Ground (TestExtension.extend M.toHeadData) :=
    ⟨H,M.ac,M.hc,M.vl,by rw [w,e];exact M.no⟩
  refine ⟨K,a,?_⟩
  change Bare.Global H n
  exact (Bare.plus_valid H n).mp ((TestExtension.valid (TestExtension.agrees M.toHeadData)
    (original_plus n)).mp ((Bare.plus_valid M.toHeadData n).mpr g))

abbrev tests := R5WJoin.checks decoder (R5WCrossJoin.query decoder extra)

theorem cert : Certified decoder (R5WReselectReview.test 1) := (extended extra).1

theorem verify : Verified decoder tests := (extended extra).2.2.1

namespace Screen
variable (F : Screen)

def Counter (M : Bare.Ground V) :=
  letI := numOrder M.toHeadData
  ∃ (_ : Zero (Num V)) (R : RawModel (Tests V)) (d t : Num V → Num V),
    KeyDecode.Numbers R.toRaw ∧ NatPlus.Mixed M.toHeadData R.toRaw ∧
    Column R M.toHeadData decoder tests d t ∧ (∀ i, F.pass (Tests V) (d i))

theorem from_real (M : Bare.Ground V) (names : BareRun.Named M.toHeadData)
    {B : Num V → Prop} (real : Reals V B)
    (desc : Descent.Path (Tests V) (F.lower (Tests V)) B) : F.Counter M := by
  let H := M.toHeadData
  letI := numOrder H
  have line := linear H
  have e : Eliminate.relation H = Tests V := funext fun j => funext fun x => funext fun y =>
    propext (names.ok j x y)
  rw [e] at line
  have raw : Descent.Path (Tests V) (Descent.restrict (Tests V) decoder.tests.dom decoder.tests.rel) B := by
    apply decoder.raw
    intro i
    obtain ⟨x,a,u,j,y,t,b,v,w,l⟩ := desc i
    exact ⟨x,a,u,j,y,t,b,v.1,w.1,l⟩
  obtain ⟨f,w,r,_,lt⟩ := R5WDescent.path_raw names decoder.tests.dom decoder.tests.rel real raw line
  have v (i) : F.vertex (Tests V) (f i) := by
    obtain ⟨x,a,_,_,_,_,_,_,hx,_⟩ := desc i
    exact (r i x).mp a ▸ hx
  obtain ⟨d,ad,ok,l⟩ := F.rebuild_words names w v (fun i j t => ⟨v j,v i,lt i j t⟩)
  obtain ⟨z,R,a,b⟩ := shared names
  have marks i := (marked cert R _).mp (ok i).1
  obtain ⟨hist,book⟩ := histories R names cert verify ad marks
  obtain ⟨lengths,cells⟩ := arrays_old R names ad
  have fall (i j) (t : i < j) : decoder.lower (Tests V) (d j) (d i) :=
    ⟨(ok j).1,(ok i).1,(l i j t).2.2⟩
  exact ⟨z,R,d,hist,a,b,⟨ad,marks,fall,fun i j t =>
    (cert.edge R (ok j).1 (ok i).1).mp (fall i j t),lengths,cells,book⟩,fun i => (ok i).2⟩

theorem proves (stop : ∀ {X : Type} {W : ℕ → X → X → Prop} (M : Bare.Ground W),
    Bare.Global M.toHeadData n → BareRun.Named M.toHeadData → ¬ F.Counter M) :
    Bare.proves (Bare.plus n) F.order := by
  apply (Bare.plus_iff _ _).mpr
  intro X W M g
  letI : Nonempty X := ⟨M.omega⟩
  refine ⟨F.total M.toHeadData,?_⟩
  obtain ⟨K,names,t⟩ := named M g
  rw [← Eliminate.tests_eq]
  letI : Nonempty (Num (TestExtension.extend M.toHeadData)) := names.frame.sorts.num
  apply F.project names.frame.aca
  rintro ⟨B,real,d⟩
  exact stop K t names (F.from_real K names real d)

end Screen
end
end R5ZHZYCover
