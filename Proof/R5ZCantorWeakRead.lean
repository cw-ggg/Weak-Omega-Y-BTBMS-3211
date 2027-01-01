import R5ZCantorThinInverse
import R5ZRoots
/-! For the full native weak domain, the only call required by cnf is on strong prefixes. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Z.Cantor.Weak
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
open OmegaY.Normalization (rank generated_rank)
open OmegaY.PTO (rho)
open Roots (raw)
open Ordinal hiding zero
open scoped Ordinal
variable {x : GeneratedExpr} {p : Word → Word}

theorem exponent_ok (hp : Primitive p) (h : R5Global.Atom (raw x)) :
    Normal Y.score (exponent p (raw x)).term ∧
    ω ^ val Y.score (exponent p (raw x)).term = rho x := by
  obtain ⟨a,u,e,d,k,v,q,w⟩ := Roots.split h
  have g : Reads (if (raw a).length = 1 then Sized.nil else Sized.single (raw a))
      (if (raw a).length = 1 then 0 else rank a.val) := by
    split
    · exact ⟨.empty,rfl⟩
    next l =>
      have eps := k.resolve_left (fun eq => l (by rw [eq];rfl))
      exact reads_leaf ((y_score a).trans (generated_rank a).symm) eps.2
  obtain ⟨b,z⟩ := g.plus (read_log hp v q)
  unfold exponent
  dsimp only [beforeDigit,suffix]
  rw [← e,← d]
  exact ⟨b,(congrArg (fun i : Ordinal.{0} => ω ^ i) z).trans w.symm⟩

theorem read (hp : Primitive p) (x : GeneratedExpr) :
    Normal Y.score (cnf p (raw x)).term ∧ val Y.score (cnf p (raw x)).term = rho x := by
  obtain ⟨xs,e,g,_,k⟩ := Roots.decompose x
  rw [cnf,← e,List.map_map]
  obtain ⟨h,u⟩ := normalize_spec ylt (xs.map (exponent p ∘ raw))
    (List.forall_mem_map.mpr fun a m => (exponent_ok hp (g a m)).1)
  rw [sum,List.map_map] at u
  rw [k]
  exact ⟨h,u.trans (congrArg List.sum (List.map_congr_left fun a m => (exponent_ok hp (g a m)).2))⟩

theorem compare_raw (hp : Primitive p) (x y : GeneratedExpr) :
    before Ylt (cnf p (raw x)) (cnf p (raw y)) = true ↔ raw x < raw y := by
  rw [before_iff ylt (read hp x).1 (read hp y).1,(read hp x).2,(read hp y).2]
  exact R5Global.less x y

end R5Z.Cantor.Weak
