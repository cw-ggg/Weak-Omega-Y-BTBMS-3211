import R5HighLevelsLogic
import R5HighActiveLoad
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

abbrev IsN (v : Layout X) (i : Fn X N) := At v (fun m t => nat m (i m t))
abbrev IsA (v : Layout X) (i : Fn X A) := At v (fun m t => ord m (i m t))

theorem test {P : Raw.Pred} (p : Raw.PRPred P) (h : IsN v i) (l : IsN v j) :
    Read v (fun m t => P m.R (m.R.pair (i m t) (j m t))) := by
  obtain ⟨d,e⟩ := h
  obtain ⟨f,g⟩ := l
  intro K r
  obtain ⟨c,h⟩ := pureCode K r (R5HighRoot.program_def (indexOf p.choose) (slot_term d) (slot_term f))
  refine ⟨c,fun m J t => (h J _).trans ?_⟩
  simp only [slot,e,g]
  exact (m.e.X.names.ok _ (i m t) (j m t)).trans
    ((m.R.test _ _ _).trans (p.choose_spec.2 m.R _))

theorem natEq (h : IsN v i) (l : IsN v j) : Read v (fun m t => i m t = j m t) :=
  (At.eq h l).congr fun m _ => (OldInduction.old_inj m.B.H).eq_iff

theorem natLt (h : IsN v i) (l : IsN v j) : Read v (fun m t => i m t < j m t) := At.mem h l

theorem ordLt (h : IsA v a) (l : IsA v b) : Read v (fun m t => a m t < b m t) := At.mem h l

def Calc (v : Layout X) (i : Fn X N) := Read (extend v nat) (fun m t => i m t.1 = t.2)
def Mark (v : Layout X) (i : Fn X A) := Read (extend v ord) (fun m t => i m t.1 = t.2)

theorem Calc.var (h : IsN v i) : Calc v i := natEq (At.fst h nat) (snd v nat)

theorem Calc.fst (h : Calc v i) (q : Fn S U) :
    Calc (extend v q) (fun m t => i m t.1) := by
  unfold Calc at *
  exact h.comp (w:=extend (extend v q) nat) (fun _ t => (t.1.1,t.2)) (0 ::: (fun n => n+2))
    (by intros; funext j; cases j <;> rfl)

theorem Calc.bind (h : Calc v i) {p : ∀ m, X m → N m → Prop}
    (d : Read (extend v nat) (fun m t => p m t.1 t.2)) :
    Read v (fun m t => p m t (i m t)) := by
  unfold Calc at h
  exact (Read.exN (p:=fun m t z => i m t = z ∧ p m t z) (h.and d)).congr fun _ _ => by simp

theorem Mark.fst (h : Mark v a) (q : Fn S U) :
    Mark (extend v q) (fun m t => a m t.1) := by
  unfold Mark at *
  exact h.comp (w:=extend (extend v q) ord) (fun _ t => (t.1.1,t.2)) (0 ::: (fun n => n+2))
    (by intros; funext j; cases j <;> rfl)

theorem Mark.bind (h : Mark v a) {p : ∀ m, X m → A m → Prop}
    (d : Read (extend v ord) (fun m t => p m t.1 t.2)) :
    Read v (fun m t => p m t (a m t)) := by
  unfold Mark at h
  exact (Read.exA (p:=fun m t z => a m t = z ∧ p m t z) (h.and d)).congr fun _ _ => by simp

theorem Calc.lt (p : Calc v i) (q : Calc v j) : Read v (fun m t => i m t < j m t) := by
  refine p.bind (p:=fun m t z => z < j m t) ?_
  refine (q.fst nat).bind (p:=fun _ t z => t.2 < z) ?_
  exact natLt ((snd v nat).fst nat) (snd _ _)

theorem Mark.lt (p : Mark v a) (q : Mark v b) : Read v (fun m t => a m t < b m t) := by
  refine p.bind (p:=fun m t z => z < b m t) ?_
  refine (q.fst ord).bind (p:=fun _ t z => t.2 < z) ?_
  exact ordLt ((snd v ord).fst ord) (snd _ _)

theorem Calc.apply {f : Raw.Func} (p : Raw.PR f) (h : Calc v i) :
    Calc v (fun m t => f m.R (i m t)) := by
  refine (h.fst nat).bind (p:=fun m t z => f m.R z = t.2) ?_
  have e := test ((p.comp Raw.PR.id.left).eq Raw.PR.id.right)
    (snd (extend v nat) nat) ((snd v nat).fst nat)
  exact e.congr fun m _ => by rw [m.R.left_pair,m.R.right_pair]

theorem Calc.pair (h : Calc v i) (l : Calc v j) :
    Calc v (fun m t => m.R.pair (i m t) (j m t)) := by
  refine (h.fst nat).bind (p:=fun m t z => m.R.pair z (j m t.1) = t.2) ?_
  refine ((l.fst nat).fst nat).bind (p:=fun m t z => m.R.pair t.2 z = t.1.2) ?_
  have s := ((snd v nat).fst nat).fst nat
  have p := test (Raw.PR.id.left.left.eq Raw.PR.id.right) s ((snd _ nat).fst nat)
  have q := test (Raw.PR.id.left.right.eq Raw.PR.id.right) s (snd _ nat)
  refine (p.and q).congr fun m _ => ?_
  simp only [m.R.left_pair,m.R.right_pair]
  constructor
  · rintro ⟨a,b⟩; rw [← a,← b,m.R.pair_unpair]
  intro e; rw [← e,m.R.left_pair,m.R.right_pair]; trivial

theorem Calc.zero (v : Layout X) : Calc v (fun m _ => m.R.zero) := by
  have h := test (Raw.PR.zero.eq Raw.PR.id.right) (snd v nat) (snd v nat)
  exact h.congr fun m _ => by rw [m.R.right_pair]

end
end R5HighLevels
