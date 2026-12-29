import R5HighRootRestricted

/-! 从原始旧图的参数槽读取最小闭根母列。三项测试均为固定语法，不带模型参数。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5HighRoot.Request
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighBody R5HighCuts R5WDescent R5WChoose
open R5WCode R5WBlocks R5WPool R5WCrossSize R4Forest
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K r : ℕ} {J : Oracle K r B} {z : Obj B}
  [LinearOrder (Num B.V)] [Zero (Num B.V)] {R : RawModel (Tests B.V)}
  {d : Num B.V → Num B.V} {m : ℕ} {D : Decoder m} {A : Raw (Tests B.V)}
  (X : Request R B.H D d A)
local infixr:67 " ::: " => Hist.cons

def mothers : Fibre B.H X.I (O B.H) :=
  ⟨member B.H R d,fun _ => ⊥,X.key,X.r.size⟩

def sourceData : Inputs B.H := ⟨X.inputs.slots,X.r,A,X.h,X.F,X.adm⟩

theorem optimal :
    let F := X.mothers
    let P := X.sourceData
    let f := X.u
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    Best F P.D P.p.rank ⊥ f := by
  have b := X.closed
  intro F P f
  letI := numOrder B.H
  letI := numBot (H:=B.H) P.h
  refine ⟨⟨b.valid.1,fun i => ⟨(b.valid.2.1 i).1,rfl⟩,b.valid.2.2⟩,?_⟩
  rintro i y ⟨u,w,e⟩ l
  exact b.min i y ⟨u,⟨w.1,fun j => ⟨(w.2.1 j).1,rfl⟩,w.2.2⟩,e⟩ l

variable (read : ∀ i y, Descent.At (Tests B.V) (Reduct.read B.V z.val) i y ↔ d i = y)
include read

theorem closedTests (t : Time K B) :
    (roots K r D).Restricted J (R5HighBody.base t z) X.sourceData X.mothers ⊥ := by
  constructor
  · intro x
    exact (closedDomain_eval R X.names read t x).trans (and_iff_left rfl).symm
  · rintro _ _ ⟨i,u,e,p,rfl⟩ ⟨j,w,h,q,rfl⟩
    refine (test_eval R (v:=num B u ::: num B w ::: R5HighBody.base t z) (J:=J)
      X.names (rootLT D) 0 1 (u:=u) (w:=w) rfl rfl).trans ?_
    rw [R.left_pair,R.right_pair]
    exact (X.cmp _ _ ⟨i,e,p⟩ ⟨j,h,q⟩).symm
  rintro _ _ ⟨_,u,_,_,rfl⟩ ⟨_,w,_,_,rfl⟩
  refine (test_eval R (v:=num B u ::: num B w ::: R5HighBody.base t z) (J:=J)
    X.names costLE 0 1 (u:=u) (w:=w) rfl rfl).trans ?_
  change _ ↔ X.r.rank (OldInduction.old B.H u) ≤ X.r.rank (OldInduction.old B.H w)
  have c := cast_order R X.names
  simp only [R.left_pair,R.right_pair,Ranking.rank,Prod.Lex.le_iff,ofLex_toLex,
    (X.cost _).1,(X.cost _).2,c.lt_iff_lt,c.le_iff_le,c.injective.eq_iff,not_lt]

theorem motherAt (t : Time K B) (i : Num B.V) (x : Obj B) :
    (roots K r D).reach.eval J (num B i ::: x ::: R5HighBody.base t z) ↔ X.u i = x := by
  have a := (X.closedTests (J:=J) read t).reach_eval i x
  have b := orbit X.sourceData X.mothers ⊥ X.u X.optimal i x
  exact a.trans b

theorem motherIn (t : Time K B) (x : Obj B) :
    (roots K r D).hit.eval J (x ::: R5HighBody.base t z) ↔ ∃ i, X.u i = x := by
  rw [Search.hit,someNum_eval]
  exact exists_congr fun i => X.motherAt read t i x
end
end R5HighRoot.Request
