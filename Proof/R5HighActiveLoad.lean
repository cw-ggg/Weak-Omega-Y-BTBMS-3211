import R5HighChoiceSpec
import R5HighRootNumeric

/-! 冻结记录的统一旧式。任意旧对象均测试日志的物理界和单值性。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5HighActive
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef OneY.PairPTO.ACA Second Function
open R5HighAux.Old R5HighBody R5HighRoot R5WDescent R5WFreeze
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K r : ℕ} {J : Oracle K r B} {v : Env B}
local infixr:67 " ::: " => Hist.cons

def pairAt (x y z : ℕ) : Code K r := (pureCode K r
  (Def.pair (slot_term z) (slot_term x) (slot_term y))).choose

theorem pairAt_eval (x y z : ℕ) : (pairAt x y z).eval J v ↔ NameCode.pair B.H (v x) (v y) = v z :=
  ((pureCode K r (Def.pair (slot_term z) (slot_term x) (slot_term y))).choose_spec _ _).trans
    NameCode.pair_eq.symm

def packAt (a x z g w : ℕ) : Code K r := .ex (.ex (.both (pairAt (z+2) (g+2) 1)
  (.both (pairAt (x+2) 1 0) (pairAt (a+2) 0 (w+2)))))

theorem packAt_eval (a x z g w : ℕ) : (packAt a x z g w).eval J v ↔
    NameCode.pair B.H (v a) (NameCode.pair B.H (v x) (NameCode.pair B.H (v z) (v g))) = v w := by
  simp only [packAt,ex_eval,R5HighBody.both_eval,pairAt_eval,Hist.cons]
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩; exact h
  exact fun h => ⟨_,_,rfl,rfl,h⟩

def putAt (g i a w : ℕ) : Code K r := allObj (iffCode (belongs 0 (w+1))
  (alt (belongs 0 (g+1)) (pairAt (i+1) (a+1) 0)))
  where iffCode (p q : Code K r) := Code.both (implies p q) (implies q p)

theorem putAt_eval (g i a w : ℕ) {j : Num B.V} {b : O B.H}
    (l : v i = num B j) (t : v a = ordObj B b) :
    (putAt g i a w).eval J v ↔ put B.H (v g) j b = v w := by
  simp only [putAt,putAt.iffCode,allObj_eval,R5HighBody.both_eval,implies_eval,belongs_eval,alt_eval,
    pairAt_eval,Hist.cons,l,t]
  have h := (NameCode.adjoin B.H (v g) (NameCode.pair B.H (num B j) (ordObj B b))).choose_spec
  constructor
  · intro e
    exact Image.ext B.H.model fun y => (h y).trans (by rw [eq_comm (b:=NameCode.pair _ _ _)]; exact ⟨(e y).2,(e y).1⟩)
  intro e y
  have he := h y
  change Mem (part B.V) y (put B.H (v g) j b) ↔ _ at he
  rw [e,eq_comm (b:=NameCode.pair _ _ _)] at he
  exact ⟨he.mp,he.mpr⟩

def same (i j : ℕ) : Code K r := (pureCode K r (Def.eq (slot_term i) (slot_term j))).choose

theorem same_eval (i j : ℕ) : (same i j).eval J v ↔ v i = v j :=
  (pureCode K r (Def.eq (slot_term i) (slot_term j))).choose_spec _ _

def nilAt (i : ℕ) : Code K r := (pureCode K r ((slot_term i).graph.eq (zero_graph _))).choose

theorem nilAt_eval (i : ℕ) : (nilAt i).eval J v ↔ v i = ordObj B (zero B.H) :=
  (pureCode K r ((slot_term i).graph.eq (zero_graph _))).choose_spec _ _

local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] (R : RawModel (Tests B.V)) (names : BareRun.Named B.H)

def valid (z g : ℕ) : Code K r := allNum (allOrd (implies (Search.atCell (g+2) 1 0)
  (.both (test (Raw.PR.id.right.lt (phys_pr.comp Raw.PR.id.left)) (z+2) 1)
    (allOrd (implies (Search.atCell (g+3) 2 0) (same 1 0))))))

include names in
theorem valid_eval (z g : ℕ) {u : Num B.V} (l : v z = num B u) :
    (valid z g).eval J v ↔ ValidLog R B.H u (v g) := by
  simp only [valid,allNum_eval,allOrd_eval,implies_eval,Search.atCell_eval,R5HighBody.both_eval,
    same_eval,Hist.cons,ordObj,(obj_inj B.H).eq_iff]
  refine forall_congr' fun i => forall_congr' fun b => imp_congr Iff.rfl (and_congr ?_ Iff.rfl)
  rw [test_eval (v:=obj B.H b ::: num B i ::: v) R names _ (z+2) 1 (u:=u) (w:=i) l rfl,R.left_pair,R.right_pair]

def load (x z g : ℕ) : Code K r := .both (valid z g) (alt
  (.both (same x z) (someNum (.both (test (reply_pr Raw.PR.id.left Raw.PR.id.right) (z+1) 0)
    (.ex (.both (nilAt 0) (putAt 0 1 0 (g+2)))))))
  (someOrd (.ex (packAt 1 0 (z+2) (g+2) (x+2)))))

include names in
theorem load_eval (x z g : ℕ) {u : Num B.V} (l : v z = num B u) :
    (load x z g).eval J v ↔ Load R B.H (v x) u (v g) := by
  rw [load,R5HighBody.both_eval,valid_eval R names _ _ l,alt_eval,R5HighBody.both_eval,same_eval,l,
    someNum_eval,someOrd_eval]
  refine and_congr Iff.rfl (or_congr (and_congr Iff.rfl (exists_congr fun j => ?_)) ?_)
  · rw [R5HighBody.both_eval,test_eval (v:=num B j ::: v) R names _ (z+1) 0 (u:=u) (w:=j) l rfl,R.left_pair,R.right_pair,ex_eval]
    simp only [R5HighBody.both_eval,nilAt_eval,Hist.cons,exists_eq_left]
    exact and_congr Iff.rfl (putAt_eval _ _ _ _ (j:=j) (b:=zero B.H) rfl rfl)
  exact exists_congr fun a => (ex_eval _).trans (exists_congr fun p => by
    rw [packAt_eval]; simp only [Hist.cons,l]; exact Iff.rfl)

end
end R5HighActive
