import R5HighRootGreedy
import R5HighUpTrace

/-! 同一份贪心公式既给出命中，也给出逐下标的旧迹。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5HighRoot.Search
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighBody R5HighCuts R5WDescent R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5HighUp (Expressed assign clip assign_eq)
open R5HighFuse (Vec Pairs Trace)
noncomputable section
variable {B : Base} {K r : ℕ} {J : Oracle K r B} {v : Env B}
  {L S : Type} [LinearOrder L] {P : Inputs B.H} {F : Fibre B.H L S} {a : Label B.H}
local infixr:67 " ::: " => Hist.cons

def pairs (c : Search K r) : Code K r := someNum (.ex (.both
  (pureCode K r (Def.pair (slot_term 2) (slot_term 1) (slot_term 0))).choose
  (reindex c.reach (1 ::: 0 ::: (fun i => i+3)))))

theorem pairs_eval {c : Search K r} (h : c.Valid J v P F a) (x : Obj B) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    c.pairs.eval J (x ::: v) ↔ Pairs B.H ((greedy P.D P.p F a).Reach B.H P.A) x := by
  simp only [pairs,someNum_eval,ex_eval,R5HighBody.both_eval,
    (pureCode K r (Def.pair (slot_term 2) (slot_term 1) (slot_term 0))).choose_spec]
  refine exists_congr fun i => exists_congr fun y => and_congr Iff.rfl (Iff.trans ?_ (reach_eval h i y))
  exact use_eval _ _ (by funext t; rcases t with _|_|t <;> rfl)

variable {i : Fin r} {c : Search K (i.val+1)} {T : Oracle K r B} {t : Time K B} {u z : Obj B}

theorem expressed (h : c.Valid (earlier T i t) (u ::: R5HighBody.base t z) P F a) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    Expressed T (Pairs B.H ((greedy P.D P.p F a).Reach B.H P.A)) := by
  let s : Obj B → Vec B.V (K+5) := fun x => Fin.cons x (Fin.cons u (assign (digits B t) z z))
  let e : ℕ → Fin (K+5) := 0 ::: (Fin.succ 0) ::: (fun j => ((clip K j).succ).succ)
  obtain ⟨q,m⟩ := removeMask i c.pairs (fun j => j.val+2)
  refine Expressed.ofCode q s e ?_ ?_
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact .inl (by simp [s];rfl)
    simp only [s,Fin.cons_succ]
    exact BoundedDef.Term.const _
  intro x
  have d : s x ∘ e = x ::: u ::: R5HighBody.base t z := by
    funext j
    rcases j with _|_|j
    · simp [s,e,Hist.cons]
    · simp [s,e,Hist.cons]
    simp only [s,e,Hist.cons,comp_apply,Fin.cons_succ]
    exact congrFun (assign_eq (digits B t) z z) j
  rw [d,m T _ t, pairs_eval h]
  funext j
  simp only [comp_apply,Hist.cons,R5HighBody.base,inputs,dif_pos j.isLt]

variable {n : ℕ} {c₀ : Search K 1} {S₀ : Obj B → Oracle K (n+6) B}
  {b : R5HighAux.Old.Tables K (n+6)}

theorem first_trace (w : R5HighUp.Ready B) (st : R5HighAux.Old.Stored B S₀)
    (sol : Solves b z (S₀ z))
    (h : c₀.Valid (Syntax.empty K B) (u ::: R5HighBody.base (bottom K B) z) P F a) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    ∀ x, Trace x (Pairs B.H ((greedy P.D P.p F a).Reach B.H P.A)) := by
  rw [← Syntax.mask (S₀ z)] at h
  exact R5HighUp.trace w st sol (expressed (i:=0) (c:=c₀) h)
end
end R5HighRoot.Search
