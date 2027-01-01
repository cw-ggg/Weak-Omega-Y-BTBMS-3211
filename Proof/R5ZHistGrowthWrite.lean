import R5ZHistGrowthTrial
set_option autoImplicit false
namespace R5Z.HistGrowth
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart
variable {w x z n k i p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {M : Menu}

open R5Z.HistStart.Bare

/-- 写回核验针对实际 `Patch`，删点由整冠试放的相等式决定。 -/
theorem Ladder.write (u : Ladder 1 (n+1) R) (v : Ladder 0 (n+1) T) (non : R ≠ [])
    (sh : shift 0 1 (forest T) = forest R) : ∃ t, Write [] [] t ∧ t.fee = fee (n+3) ∧
      t.before = forest (bar 0 (n+3)::R) ∧ t.new = forest T ∧ t.result 0 = forest T := by
  let t : Patch := ⟨fee (n+3),forest (bar 0 (n+3)::R),[],R,forest R,forest T,forest R,Tree.empty⟩
  have tail : t.child 0 = R := by
    have y := divide 1 (fee (n+3)) R
    rw [u.all_high] at y
    have k : bottom 1 (fee (n+3)) R = [] := List.append_cancel_left (y.trans (List.append_nil _).symm)
    change top 1 (fee (n+3)) R ++ (PhysBT.body 1 (bottom 1 (fee (n+3)) R)).cols = R
    rw [u.all_high,k];exact List.append_nil _
  have cut : t.cut 0 [] = bar 0 (n+3)::R := by
    have eq : (shift (0+1) t.kept.length t.trial).cols = t.child 0 := by rw [tail,show t.kept = [] by rfl,List.length_nil,shift_zero];rfl
    rw [Patch.cut,if_pos eq,tail];exact congrArg (·::R) (bare_crown _)
  have ne : forest T ≠ Tree.empty := by
    intro e;rw [e] at sh;exact non (Tree.node.inj sh.symm)
  refine ⟨t,⟨u.read,v.close sh,Forest.empty_lt ne,?_,v.trial u sh,?_⟩,rfl,rfl,rfl,?_⟩
  · obtain ⟨g,x,b⟩ := port_exists (key_fee 0 n)
    obtain ⟨j,y,a⟩ := port_exists (key_fee 1 n)
    exact ⟨g,x,b,direct_empty (Ladder.step u).entry.1.entry u.read j y a
      (u.stops j y a).le g x b (v.close sh)⟩
  · rw [List.length_nil,cut];exact (List.append_nil _).symm
  exact congrArg forest (List.append_nil _)

theorem from_tick {r : Option Patch} (a : Tick [] [] D s r)
    (f : ∀ t, r = some t → Fit 1 t.new) : attempt [] [] D s = some r := by
  have u : ∃ o, Tick [] [] D s o := ⟨_,a⟩
  rw [attempt,dif_pos u,← a.unique u.choose_spec f]

theorem Ladder.skip (u : Ladder 0 n R) (key : KeyOK 0 s) (ne : s ≠ fee (n+3)) :
    attempt [] [] (forest R) s = some none :=
  from_tick (.skip fun m => ne (u.only key m)) (by simp)

theorem Ladder.idle (u : Ladder 0 n R) (l : R.length ≤ 1) (key : KeyOK 0 s) :
    attempt [] [] (forest R) s = some none := by
  by_cases eq : s = fee (n+3)
  · subst s
    apply from_tick _ (by simp)
    cases u with
    | nil => exact .skip (fun m => by have := m.2;contradiction)
    | @step _ _ T v =>
      obtain rfl : T = [] := by simpa using l
      exact .flat v.read ((Ladder.nil (x := 0) (n := n)).close (by rfl)) le_rfl
  exact u.skip key eq

end R5Z.HistGrowth
