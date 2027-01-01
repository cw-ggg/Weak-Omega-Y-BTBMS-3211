import R5ZHistGrowthPath
set_option autoImplicit false
namespace R5Z.HistGrowth
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart
variable {w x z n k i p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {M : Menu}

/-- 非空前段若收到的整份高正文已在上界内，就不需要交换两个首截。 -/
theorem guard_small (o : Current A b D) (d : Draw A.length b s D P R V)
    (l : V ≤ shift A.length 1 (forest P)) (g : Protect.Port)
    (cl : Closes (A ++ [b]) (project A.length V) G) : Protect.beta g G ≤ forest P := by
  have se := o.closed
  rw [← unpack D] at se
  have a : Sealed (A ++ [b]) (forest P) := by rw [d.first];exact high_closed se (by simp) s
  exact (Protect.beta_le _ _).trans ((cl.project_le a).mpr l)

/-- 对非空保留段只取整段比较，对空保留段按正文 (6.1) 比较原始首截。 -/
def Direct (A : Stack) (b : Column) (D : Forest) (s : List Key) :=
  ∀ P R V, Draw A.length b s D P R V →
    if P = [] then ∃ j : Protect.Port, j.x = A.length+1 ∧ j.s = s ∧ Protect.beta j V ≤ shift A.length 1 (forest P)
    else V ≤ shift A.length 1 (forest P) ∧ ∀ g : Protect.Port, g.x = A.length → g.s = s →
      Protect.Protected g (A ++ [b]) (forest P) (forest P)

theorem guarded (o : Current A b D) (raw : Direct A b D s) : Guarded A b D s := by
  intro P R V d g x r
  have u := raw P R V d
  split at u
  · rename_i e;subst P
    obtain ⟨j,y,v,l⟩ := u
    exact ⟨empty_fixed _ _,fun _ cl => (Closes.ext (direct_empty o d j y v l g x r cl))⟩
  exact ⟨u.2 g x r,fun _ cl => guard_small o d u.1 g cl⟩

theorem ready {o : ColAddr} (path : InL E) (st : StackAt E o A) (get : E.colAt o = some b)
    (eq : D = Phys.body E o) (h : Start A b D) (e : Entrance A b D)
    (rank : Ranked (A.length+1) D.cols) (store : Store A b D)
    (m : Margins (A ++ [b]) D.cols) (pass : Passing A b D)
    (g : ∀ s ∈ menu A.length D, Direct A b D s) : Ready A b D := by
  apply ready_of_static h e rank store m pass (eq.symm ▸ path_order path st get)
  exact fun _ v => (guard_iff h.host h.entry e.shape (menu_ok v)).mp (guarded h.entry (g _ v))

end R5Z.HistGrowth
