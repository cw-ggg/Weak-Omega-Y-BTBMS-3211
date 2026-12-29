import R5HighLevelsKey
import R5HighUpCut

/-! 两次查询同一行的游标图，再比较实际旧词。任意标签均使用同一式。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
namespace R5HighLevels
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef R5HighAux.Old
open R5HighEvents R5WDescent R5HighUp R5HighBody
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
local infixr:67 " ::: " => Hist.cons
variable {B : Base} {K n r : ℕ} {z : Obj B} {G : Grid K n B} {S : Type}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {e : R5HighUp.Entry B.H K n z}

/-- 最内层是 j,i,x,y,tag,v。 -/
def row (point : Code K r) : Code K r := someNum (someNum
  (.both (reindex point (1 ::: 2 ::: (fun j => j+5)))
    (.both (reindex point (0 ::: 3 ::: (fun j => j+5)))
      (reindex compare (2 ::: 3 ::: 1 ::: 0 ::: (fun j => j+5))))))

theorem row_eval (e : R5HighUp.Entry B.H K n z) {point : Code K r} {J : Oracle K r B}
    {v : Env B} {cut : Obj B → Num B.V}
    (h : ∀ x j, point.eval J (num B j ::: x ::: v) ↔ cut x = j) (a x y : Obj B) :
    (row point).eval J (x ::: y ::: a ::: v) ↔ e.key.value x (cut x) < e.key.value y (cut y) := by
  rw [row,someNum_eval]
  refine Iff.trans (b:=∃ i j, cut x = i ∧ cut y = j ∧ e.key.value x i < e.key.value y j) (exists_congr fun i => (someNum_eval _).trans (exists_congr fun j => ?_)) ?_
  · simp only [R5HighBody.both_eval]
    exact and_congr ((use_eval _ _ (by funext t; rcases t with _|_|t <;> rfl)).trans (h x i))
      (and_congr ((use_eval _ _ (by funext t; rcases t with _|_|t <;> rfl)).trans (h y j))
        ((use_eval _ _ (by funext t; rcases t with _|_|_|_|t <;> rfl)).trans
          (compare_eval (w:=v) e x y i j)))
  simp only [exists_and_left,exists_eq_left']

def less (point : Tables K (n+6)) : Tables K (n+6) := fun i => row (point i)

variable {point : Tables K (n+6)}

theorem lessAt (e : R5HighUp.Entry B.H K n z) {A : History G}
    {F : G.E → Fibre B.H (WithBot e.L) S} (cut : G.E → Obj B → Num B.V)
    (hp : ∀ u : G.E, let i := (ofLex u.val).1; let t := (ofLex u.val).2
      ∀ x j, (point i).eval (earlier A.table i t) (num B j ::: x ::: R5HighBody.base t z) ↔
        cut u x = j)
    (key : ∀ u x, (F u).key x = e.key.value x (cut u x)) :
    R5HighChoice.Less (less point) A z F := by
  intro u i t a x y
  rw [key,key]
  exact row_eval e (hp u) _ _ _

variable (f : Fees (B:=B) e) (T : Obj B → Oracle K (n+6) B)

theorem less_eval (hp : Point point (f.book T).history z (f.book T).physical.L) :
    R5HighChoice.Less (less point) (f.book T).history z (f.book T).Y :=
  lessAt e (f.book T).physical.L.point hp (fun _ _ => rfl)

/-- 首切只需空掩码上的首游标读取。 -/
theorem less_first (e : R5HighUp.Entry B.H K n z)
    (hp : ∀ x j, (point 0).eval (R5HighRoot.Syntax.empty K B)
      (num B j ::: x ::: R5HighBody.base (R5HighRoot.bottom K B) z) ↔ e.X.cut x = j)
    (a : Label B.H) (x y : Obj B) : (less point 0).eval (R5HighRoot.Syntax.empty K B)
      (x ::: y ::: Selection.label B a ::: R5HighBody.base (R5HighRoot.bottom K B) z) ↔
      (e.X.raw e.key).key x < (e.X.raw e.key).key y :=
  row_eval e hp _ _ _

/-- 读补全游标对应的纤维。此处不需要废记录的实价或真实停止位。 -/
theorem less_cut {cut : (f.book T).grid.E → Obj B → Num B.V}
    (hp : PointAt point (f.book T).history z cut) :
    R5HighChoice.Less (less point) (f.book T).history z (f.fibres T cut) :=
  lessAt e cut hp (fun _ _ => rfl)

end
end R5HighLevels
