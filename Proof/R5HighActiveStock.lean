import R5HighActiveName
import R5HighRootMother

/-! 首池的每张票都由原图或签发图产生。首切只读签发名，无需预设实选位。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5HighActive
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef OneY.PairPTO.ACA Second Function
open R5HighAux.Old R5HighBody R5HighRoot R5WDescent R5WFreeze R5HighUp
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K r n : ℕ} {J : Oracle K r B} {v : Env B}
local infixr:67 " ::: " => Hist.cons
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] (R : RawModel (Tests B.V)) (names : BareRun.Named B.H)

/-- 输入 g,y,z,a,r,x。显式量化物理地址及更新后的整张日志。 -/
def push : Code K r := someNum (.both (test ((phys_pr.comp Raw.PR.id.left).eq Raw.PR.id.right) 3 0)
  (.ex (.both (putAt 2 1 5 0) (packAt 5 6 3 0 7))))

include names in
theorem push_eval (g : Obj B) (y z : Num B.V) (a : O B.H) (p x : Obj B) :
    push.eval J (g ::: num B y ::: num B z ::: ordObj B a ::: p ::: x ::: v) ↔
      pack B.H a p y (put B.H g (phys R z) a) = x := by
  rw [push,someNum_eval]
  let w := g ::: num B y ::: num B z ::: ordObj B a ::: p ::: x ::: v
  have h (j) := test_eval (J:=J) (v:=num B j ::: w) R names
    ((phys_pr.comp Raw.PR.id.left).eq Raw.PR.id.right) 3 0 (u:=z) (w:=j) rfl rfl
  unfold w at h
  simp only [R5HighBody.both_eval,h,R.left_pair,R.right_pair,exists_eq_left',ex_eval]
  have u (f) := putAt_eval (J:=J) (v:=f ::: num B (phys R z) ::: w) 2 1 5 0 (j:=phys R z) (b:=a) rfl rfl
  unfold w at u
  simp only [u,packAt_eval,Hist.cons,exists_eq_left']
  exact Iff.rfl

/-- 输入 a,r,x。 -/
def child : Code K r := someNum (someNum (.both (test R5WCrossStep.step_pr 1 0) (alt
  (.both (nilAt 2) (.both (same 3 1) (same 4 0)))
  (.both (reindex positive (fun _ => 2)) (.ex (.both (load 4 2 0) push))))))

include names in
theorem child_eval (a : O B.H) (p x : Obj B) :
    child.eval J (ordObj B a ::: p ::: x ::: v) ↔ R5WCrossStep.Child R B.H a p x := by
  simp only [child,someNum_eval,R5HighBody.both_eval,alt_eval,nilAt_eval,same_eval,reindex_eval,
    positive_eval,comp_apply,ex_eval,Hist.cons,push_eval R names]
  refine exists_congr fun z => exists_congr fun y => and_congr ?_ (or_congr
    (and_congr (obj_inj B.H).eq_iff Iff.rfl) (and_congr Iff.rfl (exists_congr fun g =>
      and_congr (load_eval R names _ _ _ (u:=z) rfl) Iff.rfl)))
  rw [test_eval R names _ 1 0 (v:=num B y ::: num B z ::: ordObj B a ::: p ::: x ::: v)
    (u:=z) (w:=y) rfl rfl,R.left_pair,R.right_pair]

/-- 输入 a,r,x,tag,v。零名按原图检验，正名按签发图检验。 -/
def source (K r : ℕ) : Code K r := alt
  (.both (nilAt 0) (reindex (roots K r (decoderFor (K+1))).hit (1 ::: (fun i => i+4))))
  (.both positive (.ex (.both (reindex issued (1 ::: 0 ::: (fun i => i+2)))
    (.both onDomain (someNum (Search.atCell 1 0 3))))))

variable {z : Obj B} (e : R5HighUp.Entry B.H K n z)

theorem source_eval (a : O B.H) (p x tag : Obj B) (t : Time K B) :
    (source K r).eval J (ordObj B a ::: p ::: x ::: tag ::: R5HighBody.base t z) ↔
      (R5WCrossStep.origin e.R e.X.names e.X.ad).source a p := by
  simp only [source,alt_eval,R5HighBody.both_eval,nilAt_eval,positive_eval,ex_eval,on_eval,someNum_eval,
    Search.atCell_eval,Hist.cons]
  refine or_congr (and_congr (obj_inj B.H).eq_iff (Iff.trans ?_ (e.X.motherIn (B:=B) (J:=J) e.graph t p)))
    (and_congr Iff.rfl (exists_congr fun g => and_congr (Iff.trans ?_
      (issued_eval J (p ::: x ::: tag ::: R5HighBody.base t z) a g)) Iff.rfl))
  · exact use_eval _ _ (by funext j; cases j <;> rfl)
  exact use_eval _ _ (by funext j; rcases j with _|_|j <;> rfl)

/-- 直接使用出票者的名。每个实子女都在首切读回该名。 -/
def stock (K r : ℕ) : Code K r := .ex (someOrd (.both (source K r)
  (.both child (nextAt 0 3))))

theorem stock_eval (t : Time K B) (a : Label B.H) (x : Obj B) :
    (stock K r).eval J (x ::: Selection.label B a ::: R5HighBody.base t z) ↔
      (e.X.raw e.key).member x ∧ (e.X.raw e.key).name x = a := by
  let w := x ::: Selection.label B a ::: R5HighBody.base t z
  have h (p b) := nextAt_eval (J:=J) (v:=ordObj B b ::: p ::: w) 0 3 (a:=b) rfl
  have inj : Injective (Selection.label B) := (obj_inj B.H).comp (R5WChoose.strict_tag B.H).injective
  unfold w at h
  simp only [stock,ex_eval,someOrd_eval,R5HighBody.both_eval,source_eval e,child_eval e.R e.X.names,h,
    Hist.cons,inj.eq_iff]
  constructor
  · rintro ⟨p,b,q,c,rfl⟩; exact ⟨⟨b,p,q,c⟩,e.X.signed e.key c⟩
  rintro ⟨⟨b,p,q,c⟩,rfl⟩; exact ⟨p,b,q,c,(e.X.signed e.key c).symm⟩

end
end R5HighActive
