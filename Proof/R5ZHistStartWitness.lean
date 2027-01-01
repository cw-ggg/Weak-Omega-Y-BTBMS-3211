import R5ZHistStartFees
/-! 完整首段三裸，内一高孩子四裸，在同一门重读时先截整棵。 -/
set_option autoImplicit false
namespace R5Z.HistStart.Bare
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}

theorem unique (k : KeyOK 0 s) (d : Draw 0 [] s start P R V) :
    s = fee 3 ∧ P = [] ∧ R = [bar 1 4] ∧ V = raw := by
  have y := d.layout
  change [bar 0 3,bar 1 4] = _ at y
  cases P with
  | nil =>
    have e := (List.cons.inj y).1
    have l := reply_first (by simp [Earlier] : Earlier 0 []) _ k.2.2
    have q : s = fee 3 := l.symm.trans ((congrArg (firstBill 0) e.symm).trans billed)
    subst s;exact ⟨rfl,d.same draw⟩
  | cons a P =>
    have m := first_crown k.2.2 k.2.1 [] (a::P)
    cases P with
    | nil => rw [← (List.cons.inj (List.cons.inj y).2).1] at m;contradiction
    | cons => simp at y

theorem projected (cl : Closes [[]] (project 0 raw) G) : G = raised := by
  have y : raw = shift 0 1 raised := rfl
  rw [y,project_shift] at cl
  exact Protect.close_same cl (sealed_close (seal_bar _ _ _ _ mark4' (seal_empty _))
    (fit_cons.mpr ⟨line 0 3,fit_empty _⟩).1)

theorem cutoff (g : Protect.Port) (x : g.x = 0) (q : g.s = fee 3) : Protect.beta g raised = Tree.empty := by
  have h : Above g.x g.s g.start.z (bar 0 4) := by
    rw [Protect.Port.start,x,q]
    exact History.high_iff.mpr ⟨(line 0 3).ord,.inr (by rw [same_charge];exact gt _)⟩
  have stop : ¬ Protect.ahead g g.start (tokens (bar 0 4)) := by
    rw [Protect.root_test g.first h,not_not,Protect.Port.start,x,q]
    exact ⟨[(0,Tree.empty)],rfl⟩
  rw [Protect.beta,Protect.clipped]
  change Protect.decodeRows (Guard.finish _ (Protect.trim g g.start (tokens (bar 0 4)::[]))) = _
  rw [Protect.trim_cons,if_neg stop];rfl

end R5Z.HistStart.Bare
