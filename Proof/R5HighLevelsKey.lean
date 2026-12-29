import R5HighLevelsWord
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
namespace R5HighLevels
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighBody R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
local infixr:67 " ::: " => Hist.cons
variable {X S : Ty} {v : Layout X} {i j : Fn X N} {a b : Fn X A} {x y : Fn X U}
open R5WFreeze R5WKeys R5WChanges R5WInternal R5WPool Classical

theorem heightLt (p : At v x) (q : At v y) (h : Calc v i) (l : Calc v j) :
    Read v (fun m t => m.e.split.height (x m t) (i m t) < m.e.split.height (y m t) (j m t)) :=
  (texts p q (rises p h) (rises q l)).congr fun m _ => by rw [m.e.complete.top]; rfl

theorem lengths (p : At v x) : Calc v (fun m t => lengthAt m.R m.B.H (x m t)) :=
  by
    have u := Calc.apply (len_pr (get_pr loc_pr.left.left loc_pr.right)) (addr p)
    exact u

theorem cells (p : At v x) (q : At v y) (h : Calc v i) (l : Calc v j) :
    Cmp (L:=fun m => Head m.B.H m.e.A) v
      (fun m t => R5WKeys.cell m.R m.B.H m.e.split.height (x m t) (i m t))
      (fun m t => R5WKeys.cell m.R m.B.H m.e.split.height (y m t) (j m t)) := by
  have c := Cmp.marks (parentRead p h) (parentRead q l)
  have d := Cmp.mk (L:=fun m => m.e.A) (heightLt p q h l) (heightLt q p l h)
  exact (c.lex d).pad (h.lt (lengths p)) (l.lt (lengths q))

theorem sum (h : Calc v i) (l : Calc v j) :
    Calc v (fun m t => R5WInternal.add m.R (i m t) (j m t)) := by
  have e := Calc.apply (add_pr Raw.PR.id.left Raw.PR.id.right) (h.pair l)
  exact Read.congr e fun m _ => by simp only [m.R.left_pair,m.R.right_pair]

theorem keys (p : At v x) (q : At v y) (h : Calc v i) (l : Calc v j) :
    Read v (fun m t => m.e.key.value (x m t) (i m t) < m.e.key.value (y m t) (j m t)) := by
  let f := fun (m : World) t => R5WKeys.suffix m.R m.B.H m.e.split.height (x m t) (i m t)
  let g := fun (m : World) t => R5WKeys.suffix m.R m.B.H m.e.split.height (y m t) (j m t)
  have d := Calc.var (snd v nat)
  have u := cells (p.fst nat) (q.fst nat) (sum (h.fst nat) d) (sum (l.fst nat) d)
  exact ((Cmp.first (f:=f) (g:=g) u).or ((Cmp.same (f:=f) (g:=g) u).and
    (bodies p q))).congr fun m _ => (m.e.reads.compare ..).symm

abbrev Args : Ty := fun m => U m × U m × N m × N m × Env m.B

def layout : Layout Args := fun m t =>
  t.1 ::: t.2.1 ::: nat m t.2.2.1 ::: nat m t.2.2.2.1 ::: t.2.2.2.2

theorem lookup : Read layout (fun m t =>
    m.e.key.value t.1 t.2.2.1 < m.e.key.value t.2.1 t.2.2.2.1) := by
  apply keys
  · exact ⟨0,fun _ _ => rfl⟩
  · exact ⟨1,fun _ _ => rfl⟩
  · exact Calc.var ⟨2,fun _ _ => rfl⟩
  exact Calc.var ⟨3,fun _ _ => rfl⟩

variable {B : Base} {K n r : ℕ} {z : Obj B} {J : Oracle K r B} {w : Env B}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)]

def compare : Code K r := (lookup K r).choose

theorem compare_eval (e : R5HighUp.Entry B.H K n z) (x y : Obj B) (i j : Num B.V) :
    compare.eval J (x ::: y ::: num B i ::: num B j ::: w) ↔
      e.key.value x i < e.key.value y j :=
  (lookup K r).choose_spec ⟨B,K,n,z,e⟩ J (x,y,i,j,w)

end
end R5HighLevels
