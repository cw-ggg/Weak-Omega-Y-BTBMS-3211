import OneYTruth.Gap.AuxBase
import OneYTruth.Gap.DomainCode

/-! 对任意数域程序，先传递域内边的包含，再用模型自有的自然数归纳补齐。 -/
set_option autoImplicit false
namespace R5HighBack
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Descent
variable {K r p : ℕ} {N R O : Type} [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]
  {C : Frame K r p N R O} {S : Signature K r p} {Q P : Declared.Order}

/-- 只要求域内边包含，两个比较程序可以不同。 -/
theorem edgeTruth {d e : Option ℕ} {s t : ℕ}
    (sub : ∀ x y, restrict standard d s x y → restrict standard e t x y) :
    numberTruth ((edge d s 0 1).imp (edge e t 0 1)) := by
  have f (a : Option ℕ) (x : ℕ) : (domain a x).firstOrder := by cases a <;> trivial
  have fo : ((edge d s 0 1).imp (edge e t 0 1)).firstOrder := by
    simp only [Formula.imp,edge,Formula.firstOrder,f,and_self]
  refine ⟨fo,fun ρ => ?_⟩
  apply (Formula.forget_real _ fo standard (fun _ => True) (fun _ => False) ρ (fun _ _ => False)).mp
  rw [Formula.real_imp,edge_real,edge_real]
  exact sub _ _

omit [Nonempty N] in
theorem edgeInternal (g : Good C S) {d e : Option ℕ} {s t : ℕ}
    (sub : ∀ x y, restrict standard d s x y → restrict standard e t x y) (x y : N) :
    restrict C.test d s x y → restrict C.test e t x y := by
  let v : Val N R O := ⟨Function.update (fun _ => x) 1 y,
    fun _ => Classical.arbitrary R,fun _ => Classical.arbitrary O⟩
  have h := (C.numbers g.n _ v).mp (g.truth _ (edgeTruth sub) v)
  rw [Formula.real_imp,edge_real,edge_real] at h
  simpa [v] using h

theorem shrinkEdges (g : Good C S) {d e : Option ℕ} {s t : ℕ}
    (sub : ∀ x y, restrict standard d s x y → restrict standard e t x y)
    (old : Induct C.sets (Declared.padded C.test e t)) :
    Induct C.sets (Declared.padded C.test d s) := by
  apply Declared.induction g.base
  apply (restrict_iff g.base _ _).mp
  intro q hq step
  apply old q hq
  intro x ih
  apply step x
  intro y l
  obtain ⟨a,b,c⟩ := edgeInternal g sub y x l
  exact ih y ((Declared.within a b).mpr c)

theorem shrink (g : Good C S)
    (sub : ∀ x, inside standard Q.dom x → inside standard P.dom x) (eq : Q.rel = P.rel)
    (old : Induct C.sets (Declared.padded C.test P.dom P.rel)) :
    Induct C.sets (Declared.padded C.test Q.dom Q.rel) := by
  apply shrinkEdges g _ old
  rintro x y ⟨a,b,c⟩
  exact ⟨sub x a,sub y b,eq ▸ c⟩

#print axioms edgeTruth
#print axioms edgeInternal
#print axioms shrinkEdges
#print axioms shrink
end R5HighBack
