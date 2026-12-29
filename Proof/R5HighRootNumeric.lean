import R5HighRootOrbit
import R5HighRootOpening

/-! 在旧部统一编译数值测试和原图的数值地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5HighRoot
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighBody R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K r : ℕ} {J : Oracle K r B} {v : Env B}
  {X : Base → Type} {Γ : Ctx X} {x y : Var X}
local infixr:67 " ::: " => Hist.cons

theorem program_def (t : ℕ) (a : Term Γ x) (b : Term Γ y) : Def Γ (fun B u =>
    (BareRun.formula t).eval (part B.V) (NatPlus.wObj B.H) (x B u) (y B u)) := by
  refine (omega_graph _).bind (R:=fun B u w =>
    (BareRun.formula t).eval (part B.V) w (x B u) (y B u)) ?_
  intro Y Δ π m w p
  let f := BareRun.formula t
  refine ⟨f.form 0 1 2,f.small _ _ _,fun i => if i = 0 then w else
    if i = 1 then (fun B z => x B (π B z)) else (fun B z => y B (π B z)),?_,fun _ _ => f.read 0 1 2⟩
  intro i _; dsimp only; split_ifs
  · exact p
  · exact m a
  exact m b

def program (K r t i j : ℕ) : Code K r :=
  (pureCode K r (program_def t (slot_term i) (slot_term j))).choose

theorem program_eval (names : BareRun.Named B.H) (t i j : ℕ) {u w : Num B.V}
    (l : v i = num B u) (q : v j = num B w) :
    (program K r t i j).eval J v ↔ Tests B.V t u w := by
  rw [program,(pureCode K r (program_def t (slot_term i) (slot_term j))).choose_spec]
  simp only [slot,l,q]
  exact names.ok _ _ _

variable [LinearOrder (Num B.V)] [Zero (Num B.V)] (R : RawModel (Tests B.V))

def test {P : Raw.Pred} (p : Raw.PRPred P) (i j : ℕ) : Code K r :=
  program K r (indexOf p.choose) i j

theorem test_eval (names : BareRun.Named B.H) {P : Raw.Pred} (p : Raw.PRPred P)
    (i j : ℕ) {u w : Num B.V} (l : v i = num B u) (q : v j = num B w) :
    (test p i j).eval J v ↔ P R (R.pair u w) :=
  (program_eval names _ _ _ l q).trans ((R.test _ _ _).trans (p.choose_spec.2 R _))

theorem fromWord : Raw.PRPred (fun A x => A.left (A.left x) = A.right x ∧ R5WBlocks.Occurs A (A.left x)) := (Raw.PR.id.left.left.eq Raw.PR.id.right).and (R5WBlocks.occurs_pr.pre Raw.PR.id.left)

def atAddress (K r : ℕ) : Code K r := someNum (someNum (someNum (.both (belongs 0 (K+5))
  (.both (program K r Raw.fstIndex 0 1) (.both (program K r Raw.sndIndex 0 2)
    (test fromWord 3 2))))))

theorem atAddress_eval (names : BareRun.Named B.H) {z : Obj B} {d : Num B.V → Num B.V}
    (g : ∀ i y, Descent.At (Tests B.V) (Reduct.read B.V z.val) i y ↔ d i = y)
    (t : Time K B) (u : Num B.V) :
    (atAddress K r).eval J (num B u ::: R5HighBody.base t z) ↔ R5WPool.InPool R d u := by
  simp only [atAddress,someNum_eval,R5HighBody.both_eval,belongs_eval]
  have eq (y i j : Num B.V) :
      (num B j ::: num B i ::: num B y ::: num B u ::: R5HighBody.base t z) (K+5) = z := by
    simp only [Hist.cons,R5HighBody.base,inputs,dif_neg (lt_irrefl _),ite_self]
  let e (y i j) := num B j ::: num B i ::: num B y ::: num B u ::: R5HighBody.base t z
  have left (y i j) := program_eval (J:=J) (v:=e y i j) names Raw.fstIndex 0 1 (u:=j) (w:=i) rfl rfl
  have right (y i j) := program_eval (J:=J) (v:=e y i j) names Raw.sndIndex 0 2 (u:=j) (w:=y) rfl rfl
  have mem (y i j) := test_eval R (J:=J) (v:=e y i j) names fromWord 3 2 (u:=u) (w:=y) rfl rfl
  unfold e at left right mem
  simp only [eq,left,right,mem,R.left_pair,R.right_pair]
  constructor
  · rintro ⟨y,i,j,m,l,r,h,w⟩
    exact ⟨i,h.trans ((g i y).mp ⟨j,m,l,r⟩).symm,w⟩
  rintro ⟨i,q,w⟩
  obtain ⟨j,m,l,r⟩ := (g i _).mpr rfl
  exact ⟨_,_,j,m,l,r,q,w⟩

def closedDomain (K r : ℕ) : Code K r :=
  .both (pureCode K r (Def.isNum (slot_term 0))).choose (atAddress K r)

theorem closedDomain_eval (names : BareRun.Named B.H) {z : Obj B} {d : Num B.V → Num B.V}
    (g : ∀ i y, Descent.At (Tests B.V) (Reduct.read B.V z.val) i y ↔ d i = y)
    (t : Time K B) (x : Obj B) :
    (closedDomain K r).eval J (x ::: R5HighBody.base t z) ↔ R5WBlocks.member B.H R d x := by
  rw [closedDomain,R5HighBody.both_eval,(pureCode K r (Def.isNum (slot_term 0))).choose_spec]
  constructor
  · rintro ⟨⟨u,e⟩,p⟩
    change num B u = x at e
    subst x
    exact (R5WPool.inPool_iff B.H R d u).mp ((atAddress_eval R names g t u).mp p)
  rintro ⟨i,u,e,p,rfl⟩
  exact ⟨⟨u,rfl⟩,(atAddress_eval R names g t u).mpr ⟨i,e,p⟩⟩

open R5WPool R5WCrossSize R5WCode

theorem rootLT {m : ℕ} (D : Decoder m) : Raw.PRPred (fun A z =>
    CleanLT A D (loc A (A.left z)) (loc A (A.right z))) :=
  clean_pr D (loc_pr.comp Raw.PR.id.left) (loc_pr.comp Raw.PR.id.right)

theorem costLE : Raw.PRPred (fun A z => weight A (A.left z) < weight A (A.right z) ∨
    (weight A (A.left z) = weight A (A.right z) ∧ ¬ A.right z < A.left z)) := by
  have x := weight_pr.comp Raw.PR.id.left
  have y := weight_pr.comp Raw.PR.id.right
  exact (x.lt y).or ((x.eq y).and (Raw.PR.id.right.lt Raw.PR.id.left).neg)

def roots (K r : ℕ) {m : ℕ} (D : Decoder m) : Search K r :=
  ⟨closedDomain K r,test (rootLT D) 0 1,test costLE 0 1⟩

end
end R5HighRoot
