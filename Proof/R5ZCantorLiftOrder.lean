import R5ZCantorLiftGraft
/-! Compare two independently transferred letters by indexing both trees
    in one directory. The two execution budgets can be different. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries.LiftRun
open Named (Books heads values mapAt SmallTails Rising)
variable {α β : Type} [LinearOrder α] [LinearOrder β] {A : LiftRun α} {D : LiftRun β}
variable {N : Names α} {M : Names β} {S H : α → Prop} {T J : β → Prop}
variable {x z : α} {y t : β} {f : α → Option β}

theorem Row.lt (a : A.site.Source N S H) (b : D.site.Source M T J)
    (v : S x) (w : S z) (j : T y) (k : T t)
    (l : SmallTails N [A.site.tree x]) (r : SmallTails N [A.site.tree z])
    (p : Row A D N M f x y) (q : Row A D N M f z t)
    (u : Rising f (heads (A.site.tree x) ++ heads (A.site.tree z))) (e : x < z) : y < t := by
  let n := max (A.site.size x) (A.site.size z)
  have s := a.group (ds:=[x,z]) (n:=n) (by simp [v,w]) (by simp [n])
  have xs : SmallTails N ([x,z].map A.site.tree) := by
    simp [SmallTails] at l r ⊢
    exact fun h m => m.elim (l h) (r h)
  have hi : Rising f (([x,z].map A.site.tree).flatMap heads) := by simpa using u
  have m : mapAt f (A.site.c.changeSmall D.site.c) n (A.site.tree x) = some (D.site.tree y) :=
    (fixed_map ((a.height_le v).trans (le_max_left _ _)) (a.height_le v)).trans p.applied
  have h : mapAt f (A.site.c.changeSmall D.site.c) n (A.site.tree z) = some (D.site.tree t) :=
    (fixed_map ((a.height_le w).trans (le_max_right _ _)) (a.height_le w)).trans q.applied
  have g := together a b s xs hi (rs:=[D.site.tree y,D.site.tree t]) (by
    simp only [List.map_cons,List.map_nil,List.mapM_cons,m,h,List.mapM_nil];rfl)
  have o := g.common.order a.ready.toCorrect b.ready.toCorrect a.raw b.raw s
  exact (b.order y t j k).mpr ((o.2 0 1 (by simp) (by simp) (by simp) (by simp)).1.mp
    ((a.order _ _ v w).mp e))
end R5Z.Cantor.Queries.LiftRun
