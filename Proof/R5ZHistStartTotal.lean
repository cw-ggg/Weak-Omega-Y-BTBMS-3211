import R5ZHistStartNext
/-! 从一次入场检验取得全部候选的成功式，允许首笔增长。 -/
set_option autoImplicit false
namespace R5Z.HistStart
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}

structure Ready (A : Stack) (b : Column) (D : Forest) : Prop extends Opening A b D where
  order : Orderly (A.length+1) D
  guard : ∀ s ∈ menu A.length D, Guarded A b D s

theorem runs {M : Menu} (a : Ready A b D) (sub : M ⊆ menu A.length D) (sort : M.Pairwise (· < ·)) :
    exec A b M D = some [] ∨ ∃ t, exec A b M D = some [t] ∧ t.before = D ∧ Write A b t := by
  induction M with
  | nil => exact .inl rfl
  | cons s M ih =>
    have m := sub List.mem_cons_self
    have tail : M ⊆ menu A.length D := fun _ y => sub (List.mem_cons_of_mem _ y)
    obtain ⟨lt,rest⟩ := List.pairwise_cons.mp sort
    have c := can_read a.start.entry a.enter.shape a.order.borders (menu_ok m) (a.guard _ m)
    obtain ⟨r,eq⟩ := attempt_exists a.start.host a.start.entry (menu_ok m) c
    cases r with
    | none => simpa [exec_step,eq] using ih tail rest
    | some t =>
      obtain ⟨rfl,rfl,w⟩ := tick_write (attempted eq)
      have z : exec A b M (t.result A.length) = some [] :=
        flat_menu (fun _ y => later_flat a.toOpening a.order w (lt _ y) (menu_ok (tail y)))
      exact .inr ⟨t,by simp [exec_step,eq,z],rfl,w⟩

theorem restore (a : Ready A b D) : ∃ L, execute A b D = some L ∧ Finished A b D L ∧
    (∀ t ∈ L, Returns A b D (log A.length L) t.new) ∧ L.length ≤ 1 := by
  rcases runs a (List.Subset.refl _) (menu_order _ _) with e|⟨t,e,rfl,w⟩
  · exact ⟨[],e,HistRun.complete a.start e (by simp),by simp,by simp⟩
  obtain ⟨f,_,y⟩ := single_step a.toOpening w
  exact ⟨[t],e,f,by simpa using y,by simp⟩

theorem no_growth {M : Menu} (eq : exec A b M D = some []) (m : s ∈ M) : Tick A b D s none := by
  induction M with
  | nil => contradiction
  | cons q M ih =>
    rcases exec_cons eq with ⟨j,r⟩|⟨_,_,f,_⟩
    · rcases List.mem_cons.mp m with rfl|m
      · exact j
      exact ih r m
    contradiction

theorem grows (a : Ready A b D) (m : s ∈ menu A.length D) (d : Draw A.length b s D P R V)
    (gt : shift A.length 1 (forest P) < V) :
    ∃ t, execute A b D = some [t] ∧ Finished A b D [t] ∧ Returns A b D (log A.length [t]) t.new := by
  obtain ⟨L,e,f,u,y⟩ := restore a
  cases L with
  | nil =>
    have w := no_growth e m
    cases w with
    | skip g => exact (g d.matched).elim
    | flat h cl b =>
      obtain ⟨rfl,rfl,rfl⟩ := d.same h
      exact (gt.not_ge ((project_le _ _ _).mp (cl.ext.trans b))).elim
  | cons t L =>
    obtain rfl : L = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at y;omega)
    exact ⟨t,e,f,u _ List.mem_cons_self⟩

end R5Z.HistStart
