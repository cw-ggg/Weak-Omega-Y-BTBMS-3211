import R5ZHistPrefixNext
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}
variable {t : Patch}

theorem pureEnd (h : pureTop x b V = some s) : ∃ U a, s = U ++ [a] ∧ positivePure a = true := by
  simp only [pureTop,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
  obtain ⟨_,_,_,_,_,_,_,_,a,_,_,test,eq⟩ := h
  split at test
  · rename_i yes
    rw [← Option.some.inj eq,add_eq,Guard.add]
    exact ⟨_,_,rfl,by simp only [Bool.and_eq_true] at yes;exact yes.1⟩
  contradiction

theorem ordinaryHigher (old : Raw (A ++ [b]) (headColumn A.length (A.length+1) b Q) V s)
    (off : ∀ U a, s = U ++ [a] → positivePure a = true → rest (priceRow A.length b) s ≠ []) :
    Higher A b Q V s := by
  refine ⟨old,fun y e => ?_⟩
  obtain ⟨U,a,z,f⟩ := pureEnd e
  exact off _ _ z f y

theorem markedHigher (o : Current A b t.before) (w : Write A b t)
    (old : Raw (A ++ [b]) (headColumn A.length (A.length+1) b t.fee) t.read s)
    (marked : mark (priceRow A.length b) ≠ none) : Higher A b t.fee t.read s := by
  have clear := gate_clear o.cap (first_payment o.fit.2 w.read.layout w.read.earlier w.key.1) w.read.openGate.1
  obtain ⟨i,m⟩ := Option.ne_none_iff_exists'.mp marked
  obtain ⟨j,u,_⟩ := marked_reply _ w.key.1 w.key.2.1 clear m
  refine ⟨old,fun _ => ?_⟩
  unfold pureTop;rw [head_relative (by omega) b w.key.1];simp [guard,u]
end R5Z.HistPrefix
