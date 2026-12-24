import R5WPoolKeys

/-! Reserve the finite ordinals for numerical occurrences. The remaining old
objects use the old catalogue shifted by omega. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WPool
open R5WInternal R5WCode OneY.PairPTO.ACA Second R5WDescent R5WRead Function
open OmegaY.PTO.Gap Thin Reduct Classical R5KProgram R4Forest HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical BoundedDef HullTriangle
noncomputable section
variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V} {ex : Bool} {k : Nat}

/-- Extend an actual numerical map to all of the old sort. -/
def patch (H : HeadData V) (f : Num V → Num V) (g : Old V → O H) (x : Old V) : O H :=
  if h : ∃ i, OldInduction.old H i = x then HeadClock.cast H (f h.choose) else g x

theorem patch_at (f : Num V → Num V) (g : Old V → O H) (i : Num V) :
    patch H f g (OldInduction.old H i) = HeadClock.cast H (f i) := by
  have h : ∃ j, OldInduction.old H j = OldInduction.old H i := ⟨_,rfl⟩
  rw [patch,dif_pos h,OldInduction.old_inj H h.choose_spec]

theorem patch_eval {f : Num V → Num V} {g : Old V → O H}
    (a : NumGraph V f) (b : Eval V {old} mark g) : Eval V {old} mark (patch H f g) := by
  obtain ⟨r,read⟩ := a
  let Γ := up {old (V := V)} (mark (H := H))
  let Δ := up Γ (nat (V := V))
  have x : Term {old} (old (V := V)) := .inl rfl
  have e : Def V Δ (fun z => OldInduction.old H z.2 = z.1.1) :=
    eq_old_def (x := fun z => OldInduction.old H z.2) (Term.snd _ _) ((x.fst _).fst _)
  have m := e.ex (numbers H)
  have t : Def V Δ (fun z => HeadClock.cast H (f z.2) = z.1.2) := by
    have c : Calc H Δ (fun z => f z.2) :=
      (Def.entry (Term.const r.val) ((Term.snd Γ nat).fst nat) (Term.snd _ _)).congr
        fun z => (read z.1.2 z.2).trans eq_comm
    exact Eval.useNum (H := H) c (S := fun z => HeadClock.cast H z.2 = z.1.1.2)
      (eq_mark (x := fun z : ((Old V × O H) × Num V) × Num V => HeadClock.cast H z.2) (y := fun z => z.1.1.2)
        (Term.snd _ _) (((Term.snd _ _).fst _).fst _))
  refine (((e.and t).ex (numbers H)).or (m.neg.and b)).congr ?_
  rintro ⟨v,y⟩
  dsimp only
  by_cases w : ∃ i, OldInduction.old H i = v
  · obtain ⟨i,rfl⟩ := w
    rw [patch_at]
    simp only [(OldInduction.old_inj H).eq_iff,exists_eq_left,exists_eq,not_true,false_and,or_false]
  rw [patch,dif_neg w]
  exact ⟨fun h => h.elim (fun ⟨i,l,_⟩ => (w ⟨i,l⟩).elim) And.right,fun h => .inr ⟨w,h⟩⟩

def high (p : Ranking H) (x : Old V) := HeadClock.add H (omega H) (p.code x)

theorem high_eval (p : Ranking H) : Eval V {old} mark (high p) := by
  refine (p.codeDef.fst mark).bind (bounded H)
    (S := fun z => HeadClock.add H (omega H) z.2 = z.1.2) ?_
  exact HeadClock.add_def (x := fun _ => omega H) (y := Prod.snd) (z := fun z : (Old V × O H) × O H => z.1.2)
    (Term.const _) (Term.snd _ _) ((Term.snd _ _).fst _)

theorem patch_injective (p : Ranking H) : Injective (patch H id (high p)) := by
  letI := numOrder H
  have small (i : Num V) (x : Old V) : HeadClock.cast H i < high p x :=
    (num_lt_omega H i).trans_le (grows H _ _)
  intro x y e
  by_cases l : ∃ i, OldInduction.old H i = x
  · obtain ⟨i,rfl⟩ := l
    rw [patch_at] at e
    by_cases r : ∃ j, OldInduction.old H j = y
    · obtain ⟨j,rfl⟩ := r
      rw [patch_at] at e
      exact congrArg _ ((cast_strict H).injective e)
    rw [patch,dif_neg r] at e
    exact ((small i y).ne e).elim
  rw [patch,dif_neg l] at e
  by_cases r : ∃ j, OldInduction.old H j = y
  · obtain ⟨j,rfl⟩ := r
    rw [patch_at] at e
    exact ((small j x).ne e.symm).elim
  rw [patch,dif_neg r] at e
  exact p.inj ((HeadClock.strict H _).injective e)

variable [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))

theorem prices (M : Thin.Model ex k V) (names : BareRun.Named M.toHeadData) :
    ∃ p, Priced M.toHeadData R p := by
  let H := M.toHeadData
  have init : Eval V {old} mark (fun _ : Old V => zero H) :=
    eq_mark (x := fun _ => zero H) (y := Prod.snd) (Term.const _) (Term.snd _ _)
  obtain ⟨q,_⟩ := ranking M init
  have g := run_graph R names (charge_pr.comp loc_pr)
  refine ⟨⟨_,_,patch_eval g init,patch_eval (run_graph R names Raw.PR.id) (high_eval q),
    patch_injective q⟩,fun i => ⟨patch_at (H := H) (fun z => charge R (loc R z)) (fun _ => zero H) i,patch_at id (high q) i⟩⟩

include R in
theorem cast_order (names : BareRun.Named H) : StrictMono (HeadClock.cast H) := by
  intro i j l
  exact (num_lt names i j).mp ((congrFun (congrFun R.less i) j).mpr l)

theorem numeric_priority (d : Num V → Num V) (names : BareRun.Named H) {p : Ranking H}
    (w : Priced H R p) : R5WBlocks.NumeralTest R d H (fun x y => p.rank x ≤ p.rank y) := by
  have a := charge_pr.comp loc_pr
  have x := a.comp Raw.PR.id.left
  have y := a.comp Raw.PR.id.right
  have tr := (x.lt y).or ((x.eq y).and (Raw.PR.id.right.lt Raw.PR.id.left).neg)
  refine ⟨_,tr,?_⟩
  intro i j _ _
  have f := cast_order R names
  simp only [R.left_pair,R.right_pair,Ranking.rank,Prod.Lex.le_iff,ofLex_toLex,
    (w i).1,(w i).2,(w j).1,(w j).2,f.lt_iff_lt,f.le_iff_le,f.injective.eq_iff,not_lt]

end
end R5WPool
