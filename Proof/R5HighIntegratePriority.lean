import R5HighCover

/-! 以首切程序的优先级式在每个旧集的平方上取迹。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace R5HighIntegrate
open OmegaY.PTO.Gap Thin Reduct HeadClock OneY.PairPTO.ACA Second Function
open HeadClock.OldDef R5HighBody R5HighAux.Old R5HighRoot R5HighUp
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B} {S : Obj B → Oracle K (n+6) B}
  {p : Bodies K n} {q : Search K 1}
local infixr:67 " ::: " => Hist.cons

def ordered (q : Search K 1) : Code K 1 := .ex (.ex (.both
  (pureCode K 1 (Def.pair (slot_term 2) (slot_term 0) (slot_term 1))).choose
  (reindex q.priority (0 ::: 1 ::: (fun j => j+3)))))

local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] (e : Entry B.H K n z) (agree : q.Agrees e.X e.key z)

def comparison (a : Obj B) := ∃ y x, Graph.Pair (part B.V) a x y ∧
  e.X.inputs.p.rank x ≤ e.X.inputs.p.rank y

include agree

theorem expressed (T : Oracle K (n+6) B) : Expressed T (comparison (B:=B) e) := by
  let u := ordObj B (zero B.H)
  let t := bottom K B
  let s : Obj B → R5HighFuse.Vec B.V (K+5) := fun x => Fin.cons x (Fin.cons u (assign (digits B t) z z))
  let a : ℕ → Fin (K+5) := 0 ::: (Fin.succ 0) ::: (fun j => ((clip K j).succ).succ)
  obtain ⟨r,m⟩ := removeMask (0 : Fin (n+6)) (ordered q) (fun j => j.val+2)
  refine Expressed.ofCode r s a ?_ ?_
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact .inl (by simp [s];rfl)
    simp only [s,Fin.cons_succ]
    exact BoundedDef.Term.const _
  intro x
  have d : s x ∘ a = x ::: u ::: R5HighBody.base t z := by
    funext j
    rcases j with _|_|j
    · simp [s,a,Hist.cons]
    · simp [s,a,Hist.cons]
    simp only [s,a,Hist.cons,comp_apply,Fin.cons_succ]
    exact congrFun (assign_eq (digits B t) z z) j
  have dig : digits B t = (x ::: u ::: R5HighBody.base t z) ∘ (fun j => j.val+2) := by
    funext j
    simp only [comp_apply,Hist.cons,R5HighBody.base,inputs,dif_pos j.isLt]
  rw [d,m T _ t dig,show t = bottom K B from rfl,Syntax.mask]
  change (ordered q).eval (Syntax.empty K B) (x ::: u ::: R5HighBody.base (bottom K B) z) ↔ _
  simp only [ordered,ex_eval,R5HighBody.both_eval,
    (pureCode K 1 (Def.pair (slot_term 2) (slot_term 0) (slot_term 1))).choose_spec]
  refine exists_congr fun y => exists_congr fun w => and_congr Iff.rfl
    (Iff.trans ?_ ((agree (zero B.H)).priority w y))
  exact use_eval _ _ (by funext i; rcases i with _|_|i <;> rfl)

variable (w : Ready B) (st : Stored B S) (sol : Solves p.tables z (S z))
include w st sol

theorem square (b : Obj B) : ∃ r, ∀ x y, Graph.Entry (part B.V) r x y ↔
    Mem (part B.V) x b ∧ Mem (part B.V) y b ∧ e.X.inputs.p.rank x ≤ e.X.inputs.p.rank y := by
  obtain ⟨s,h⟩ := TestGraphs.product B.H.model b b
  obtain ⟨r,d⟩ := R5HighUp.trace w st sol (expressed e agree _) s
  refine ⟨r,fun x y => ?_⟩
  constructor
  · rintro ⟨a,m,l⟩
    obtain ⟨u,_,_,p,c⟩ := (d a).mp m
    obtain ⟨_,i,_,j,v⟩ := (h a).mp u
    obtain ⟨rfl,rfl⟩ := l.injective p
    obtain ⟨rfl,rfl⟩ := l.injective v
    exact ⟨i,j,c⟩
  rintro ⟨i,j,c⟩
  obtain ⟨a,v⟩ := Image.pair B.H.model x y
  exact ⟨a,(d _).mpr ⟨(h a).mpr ⟨_,i,_,j,v⟩,_,_,v,c⟩,v⟩

open R5WArrivals (Test Var)
open Bare.Endpoint.Local (old)

theorem priority : Test B.H (BoundedDef.up {old} old)
    (fun v => e.X.inputs.p.rank v.1 ≤ e.X.inputs.p.rank v.2) := by
  have t : Var {old} (old (V:=B.V)) := rfl
  refine ⟨e.X.inputs.p.compare (x:=Prod.fst) (y:=Prod.snd)
    (.inl (t.fst _)) (.inl (Var.snd _ _)),fun b => ?_⟩
  obtain ⟨f,l⟩ := square e agree w st sol b
  refine ⟨_,Bare.Endpoint.Local.Def.entry (Bare.Endpoint.Local.Term.const _ (.old f.property))
    ((t.fst _).term _) (Bare.Endpoint.Local.Term.snd _ _ _),fun v h => ?_⟩
  have a := h _ (t.fst _)
  have c := h _ (Var.snd _ _)
  rw [← Image.entry_part B.H f v.1 v.2,l]
  exact (and_iff_right a).trans (and_iff_right c)

end
end R5HighIntegrate
