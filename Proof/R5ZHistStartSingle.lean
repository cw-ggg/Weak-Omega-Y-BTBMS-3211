import R5ZHistStartGuard
/-! 放开本根的所有直接回复。只在首父链真正穿过高付直接孩子时取旧界。 -/
set_option autoImplicit false
namespace R5Z.HistStart
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}

def Passing (A : Stack) (b : Column) (D : Forest) := ∀ B c H i, Place (A ++ [b]).length D B c H →
    Exit (A ++ [b] ++ B) c i A.length → ∀ p, PhysBT.parent (priceRow (A ++ [b] ++ B).length c) 0 = some p →
    p < (A ++ [b] ++ B).length → Through (A ++ [b] ++ B) A.length (due (priceRow (A ++ [b] ++ B).length c) i) p →
    H ≤ shift A.length ((A ++ [b] ++ B).length-A.length) D

theorem before {M : Log} (h : Host A b) (o : Current A b t.before) (w : Write A b t)
    (steps : Undoes A.length t.before M) (er : ∀ e ∈ M, Early A.length e.1)
    (fr : Framed (HistRun.anchor A.length t+1) (area A.length t)) (old : Passing A b t.before) :
    Before A b t.before M t := by
  intro U c F i v e l
  obtain ⟨H,j,le⟩ := selected_place w.read.selection v
  have gap := push_exit h.sound w.key.1 t.kept e
  rw [shiftVal,if_neg (by omega)] at gap
  have small := push_due w.key.1 t.kept l
  have y := old _ _ _ i j
  have sound := column_sound h.sound (by simpa using o.fit.2) j
  rw [← List.append_assoc,← List.append_assoc] at y sound
  have pi := place_space v t.kept
  have len := anchor_len A b t
  change Place (aboard A b t).length _ _ _ _ at pi
  rw [len] at pi
  obtain ⟨p,m,a,k⟩ := selected_through len (by unfold HistRun.anchor;omega) (actual_within w o.fit fr)
    (w.area_fit o.fit).2 pi sound (crown_over w.key.1 w.key.2.1 small)
  exact strip_space h.sound w.key.1 le_rfl er (le.trans ((y gap p m a k).trans (shift_le_shift_D3 _ _ (steps.bound _))))

structure Opening (A : Stack) (b : Column) (D : Forest) : Prop where
  start : Start A b D
  enter : Entrance A b D
  rank : Ranked (A.length+1) D.cols
  store : Store A b D
  pass : Passing A b D
  own : ∀ s, KeyOK A.length s → ∀ P R V, Draw A.length b s D P R V →
    Margin (A ++ [b]) (headColumn A.length (A.length+1) b s) V

theorem single_step (a : Opening A b t.before) (w : Write A b t) :
    Finished A b t.before [t] ∧ Low A.length t ∧ Returns A b t.before (log A.length [t]) t.new := by
  have h := a.start.host
  have o := a.start.entry
  obtain ⟨q,_,_,fr⟩ := a.enter.advance h o w
  obtain ⟨p,res,n⟩ := w.step h o q
  have tr : Trace A b t.before [t] := by
    refine ⟨.more p (by simp) .nil,res,?_⟩
    intro u m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨w,o,n,res⟩
  obtain ⟨pn,pr⟩ := w.paid a.start.paid o.fit.1 q.weak
  have f : Finished A b t.before [t] := by
    refine ⟨tr,tr.account h o a.start.low,pr,?_⟩
    intro u m
    obtain rfl := List.mem_singleton.mp m
    exact paid_limits pn
  have s := write_store h w o n q (List.prefix_refl _) w.read.selection a.store
  have old := before h o w tr.moves.undo tr.moves.early fr a.pass
  exact ⟨f,border h w res.fit (after_ranked h w o a.rank),settle_margin h f List.mem_cons_self s old
    (a.own _ ⟨w.key.2.1,w.key.2.2,w.key.1⟩ _ _ _ w.read)⟩

end R5Z.HistStart
