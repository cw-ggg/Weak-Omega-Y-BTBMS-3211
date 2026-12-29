import R5HighBodyCell

/-! 严格早历史的五个原子。路径可取任意内部自然数长度。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5HighBody
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second HeadClock HeadClock.OldDef Function
open R5HighAux.Old
open R5HighCuts (Slice)
noncomputable section
variable {B : Base} {K r : ℕ}

def base (t : Time K B) (z : Obj B) := inputs (digits B t) z z

structure Atoms (K r : ℕ) where
  active : Code K r
  ready : Code K r
  edge : Code K r
  seed : Code K r
  hit : Code K r

namespace Atoms
variable (A : Atoms K r)
local infixr:67 " ::: " => Hist.cons

structure Matches (J : Oracle K r B) (t : Time K B) (z : Obj B) (s : Slice B.H) : Prop where
  active : A.active.eval J (base t z)
  ready : ∀ a, A.ready.eval J (ordObj B a ::: base t z) ↔ s.ready a
  edge : ∀ a b, A.edge.eval J (ordObj B a ::: ordObj B b ::: base t z) ↔ s.edge a b
  seed : ∀ x, A.seed.eval J (x ::: base t z) ↔ s.seed x
  hit : ∀ a x, A.hit.eval J (ordObj B a ::: x ::: base t z) ↔ s.hit a x

/-- 读入终点 b、起点 a 及基础赋值。最内层的位序为 y,x,i,n,g,b,a。 -/
def path : Code K r := .ex (someNum (.both (readCell 1 0 3) (.both (readZero 1 2)
  (allNum (implies (belongs 0 1) (someOrd (someOrd (.both (readNext 4 2 1)
    (.both (readCell 4 2 0) (reindex A.edge (1 ::: 0 ::: (fun i => i+7))))))))))))

def skip (p : Code K r) : Code K r := reindex p (0 ::: (fun i => i+2))

def kept : Code K r := allOrd (implies A.path (skip A.ready))

def selected : Code K r := alt A.seed (someOrd (.both (skip A.kept) A.hit))

variable {J : Oracle K r B} {t : Time K B} {z : Obj B} {s : Slice B.H}
  (h : A.Matches J t z s)

theorem skip_eval (p : Code K r) (x y : Obj B) (v : Env B) :
    (skip p).eval J (x ::: y ::: v) ↔ p.eval J (x ::: v) :=
  use_eval p _ (by funext i; cases i <;> rfl)

include h

theorem path_eval (a b : O B.H) :
    A.path.eval J (ordObj B b ::: ordObj B a ::: base t z) ↔ R5HighCuts.Path s.edge a b := by
  letI := Canonical.numOrder B.H
  simp only [path,ex_eval,someNum_eval,both_eval,readCell_eval,readZero_eval,allNum_eval,
    implies_eval,belongs_eval,someOrd_eval,readNext_eval]
  refine exists_congr fun g => exists_congr fun n => and_congr (cell_iff g n a)
    (and_congr (cell_iff g _ b) (forall_congr' fun i => imp_congr Iff.rfl ?_))
  refine exists_congr fun x => exists_congr fun y => and_congr (after_iff g i x)
    (and_congr (cell_iff g i y) (Iff.trans ?_ (h.edge x y)))
  exact use_eval A.edge _ (by funext j; rcases j with _|_|j <;> rfl)

theorem kept_eval (a : O B.H) : A.kept.eval J (ordObj B a ::: base t z) ↔ s.kept a := by
  rw [kept,allOrd_eval]
  refine forall_congr' fun b => ?_
  rw [implies_eval,A.path_eval h,skip_eval,h.ready]

theorem selected_eval (x : Obj B) : A.selected.eval J (x ::: base t z) ↔ s.selected x := by
  rw [selected,alt_eval,h.seed,someOrd_eval]
  refine or_congr Iff.rfl (exists_congr fun a => ?_)
  rw [both_eval,skip_eval,A.kept_eval h,h.hit]

end Atoms
end
end R5HighBody
