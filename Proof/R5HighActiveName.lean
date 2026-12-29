import R5HighActiveLoad

/-! 以实际冻结日志判定底名与正名。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5HighActive
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef OneY.PairPTO.ACA Second Function
open R5HighAux.Old R5HighBody R5HighRoot R5WDescent R5WFreeze R5HighUp
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K r : ℕ} {J : Oracle K r B} {v : Env B}
local infixr:67 " ::: " => Hist.cons
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] (R : RawModel (Tests B.V)) (names : BareRun.Named B.H)

theorem parentTest : Raw.PRPred (fun A w => R5WHistory.Parent A (R5WFreeze.row A
    (A.left (A.left w))) (A.right (A.left w)) (A.right w)) := by
  have z := R5WPool.loc_pr.comp Raw.PR.id.left.left
  exact R5WHistory.parent_pr (R5WInternal.get_pr z.left.left z.right) Raw.PR.id.left.right Raw.PR.id.right

def parentAt (z j i : ℕ) : Code K r := someNum (.both (test (Raw.PR.id.left.left.eq Raw.PR.id.right) 0 (z+1))
  (.both (test (Raw.PR.id.left.right.eq Raw.PR.id.right) 0 (j+1)) (test parentTest 0 (i+1))))

include names in
theorem parentAt_eval (z j i : ℕ) {u k m : Num B.V}
    (l : v z = num B u) (p : v j = num B k) (q : v i = num B m) :
    (parentAt z j i).eval J v ↔ R5WHistory.Parent R (R5WBranches.head R u) k m := by
  rw [parentAt,someNum_eval]
  have h (s : Num B.V) {P : Raw.Pred} := test_eval (J:=J) (v:=num B s ::: v) R names (P:=P)
  have e (w) : (Code.both (test (Raw.PR.id.left.left.eq Raw.PR.id.right) 0 (z+1))
      (.both (test (Raw.PR.id.left.right.eq Raw.PR.id.right) 0 (j+1)) (test parentTest 0 (i+1)))).eval J
      (num B w ::: v) ↔ R.left w = u ∧ R.right w = k ∧
        R5WHistory.Parent R (R5WBranches.head R (R.left w)) (R.right w) m := by
    rw [R5HighBody.both_eval,R5HighBody.both_eval,h w _ 0 (z+1) (u:=w) (w:=u) rfl l,
      h w _ 0 (j+1) (u:=w) (w:=k) rfl p,h w _ 0 (i+1) (u:=w) (w:=m) rfl q,
      R.left_pair,R.right_pair,R.right_pair,R.right_pair,R.left_pair,R.left_pair]
  simp only [e]
  constructor
  · rintro ⟨_,rfl,rfl,t⟩; exact t
  exact fun t => ⟨R.pair u k,R.left_pair _ _,R.right_pair _ _,by rw [R.left_pair,R.right_pair]; exact t⟩

/-- 最内层为 i,g,z,a,j,x。 -/
def ask : Code K r := someNum (.ex (.both (load 4 1 0)
  (someNum (.both (parentAt 2 4 0) (Search.atCell 1 0 3)))))

include names in
theorem ask_eval (a : O B.H) (j : Num B.V) (x : Obj B) :
    ask.eval J (ordObj B a ::: num B j ::: x ::: v) ↔ consult R B.H x j a := by
  simp only [ask,someNum_eval,ex_eval,R5HighBody.both_eval,Search.atCell_eval]
  refine exists_congr fun z => exists_congr fun g => and_congr (load_eval R names _ _ _ (u:=z) rfl)
    (exists_congr fun i => and_congr (parentAt_eval R names _ _ _ (u:=z) (k:=j) (m:=i) rfl rfl rfl) Iff.rfl)

def nextAt (i j : ℕ) : Code K r := (pureCode K r (Def.succ (slot_term i) (slot_term j))).choose

omit [Zero (Num B.V)] in
theorem nextAt_eval (i j : ℕ) {a : O B.H} (l : v i = ordObj B a) :
    (nextAt i j).eval J v ↔ Selection.label B ↑a = v j := by
  rw [nextAt,(pureCode K r (Def.succ (slot_term i) (slot_term j))).choose_spec]
  simp only [slot,l]
  exact ⟨fun t => Image.ext B.H.model fun u => (HeadClock.succ B.H a u).trans (t u).symm,
      fun t => t ▸ HeadClock.succ B.H a⟩

/-- 位序为 j,x,tag。空名由无实际查询见证刻画。 -/
def labelAt : Code K r := alt (someOrd (.both ask (nextAt 0 3)))
  (.both (someOrd ask).neg (nilAt 2))

include names in
theorem labelAt_eval (j : Num B.V) (x : Obj B) (a : Label B.H) :
    labelAt.eval J (num B j ::: x ::: Selection.label B a ::: v) ↔ label R B.H x j = a := by
  let w := num B j ::: x ::: Selection.label B a ::: v
  have t (b) := nextAt_eval (J:=J) (v:=ordObj B b ::: w) 0 3 (a:=b) rfl
  have h (p : Code K r) : p.neg.eval J w ↔ ¬p.eval J w := Iff.rfl
  have inj : Injective (Selection.label B) := (obj_inj B.H).comp (R5WChoose.strict_tag B.H).injective
  unfold w at t h
  simp only [labelAt,alt_eval,h,someOrd_eval,R5HighBody.both_eval,ask_eval R names,t,nilAt_eval,Hist.cons,
    ← label_iff R]
  change (∃ b : O B.H, label R B.H x j = ↑b ∧ Selection.label B ↑b = Selection.label B a) ∨
    (¬∃ b : O B.H, label R B.H x j = ↑b) ∧ Selection.label B a = Selection.label B ⊥ ↔ _
  cases label R B.H x j using WithBot.recBotCoe <;> simp [inj.eq_iff,eq_comm]

end
end R5HighActive
