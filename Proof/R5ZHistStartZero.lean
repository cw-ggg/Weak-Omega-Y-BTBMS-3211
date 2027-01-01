import R5ZHistStartCuts
/-! 上游两个入口的本根假设已经排除每一笔真增长。给出实际成功式。 -/
set_option autoImplicit false
namespace R5Z.HistStart
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}

theorem flat_menu {K : Menu} (none : ∀ s ∈ K, Tick A b D s .none) : exec A b K D = some [] := by
  induction K with
  | nil => rfl
  | cons s K ih =>
    have tick := none s List.mem_cons_self
    have ex : ∃ u, Tick A b D s u := ⟨_,tick⟩
    have a : attempt A b D s = some .none := by
      rw [attempt,dif_pos ex]
      exact congrArg some (tick.unique ex.choose_spec (by simp)).symm
    simp [exec_step,a,ih (fun _ m => none _ (List.mem_cons_of_mem _ m))]

theorem unaltered (ear : Earlier A.length b) (n : Noninc (tokens (priceRow A.length b)))
    (fit : Fit (A.length+1) D) (se : Sealed (A ++ [b]) D) (names : Borders A.length D)
    (old : ∀ s, KeyOK A.length s → ∀ P R V, Draw A.length b s D P R V → AtGate A.length D P R) :
    execute A b D = some [] := by
  apply flat_menu
  intro s m
  by_cases hit : Matched A.length b s D
  · have k := menu_ok m
    obtain ⟨P,R,V,d⟩ := names.draw k hit
    obtain ⟨G,cl,_⟩ := projection_unique (A ++ [b]) A.length (d.formed fit.1)
    exact .flat d cl (flat ear n k fit.2 se d (old _ k _ _ _ d) cl)
  exact .skip hit

theorem execute_native (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b)
    (se : Sealed (A ++ [b]) (Phys.body E o)) : execute A b (Phys.body E o) = some [] := by
  have n := native_order std o
  rw [same_native get st.len.symm] at n
  have ear := (st.sound (std_inL std).1 get) A.length (by simp)
  rw [read_prefix (List.prefix_refl _)] at ear
  refine unaltered ear n (native_fit std st get) se (native_borders std st get) ?_
  intro s k P R V d
  obtain ⟨i,e,_⟩ := crown_exit ear k P
  have v : Place (A ++ [b]).length (Phys.body E o) P (crown A.length b s P)
      (PhysBT.body ((A ++ [b]).length+P.length) R) := by rw [← unpack (Phys.body E o),d.layout];exact here _ _ _ _
  obtain ⟨y,h,f,r,u⟩ := actual_place st get (List.prefix_refl _) v
  have z := u.trans (exits std h f r e).le
  rw [show (A ++ [b] ++ P).length-A.length=1+P.length by simp;omega,
    List.length_append,List.length_singleton] at z
  exact z

theorem execute_local (h : Host A b) (o : Current A b D) (names : Borders A.length D)
    (m : Margin A b D) : execute A b D = some [] :=
  unaltered h.ear h.sorted o.fit o.closed names
    (fun _ k _ _ _ d => margin_at h.ear o k m d.openGate.1 d.layout d.earlier)

theorem local_only (h : Host A b) (o : Current A b D) (m : Margin A b D)
    (run : execute A b D = some L) : L = [] := by
  cases L with
  | nil => rfl
  | cons t L =>
    have eq := first run
    rw [← eq] at o m
    exact (margin_no_write h o m (written run _ List.mem_cons_self).2).elim

theorem restore_local (h : Start A b D) (names : Borders A.length D) (m : Margin A b D) :
    execute A b D = some [] ∧ Finished A b D [] := by
  have run := execute_local h.host h.entry names m
  exact ⟨run,HistRun.complete h run (by simp)⟩

/-- 在原件上给出整个入场体的真实返回，免去 Needed 和 Eligible 的过滤。 -/
theorem restore_native (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b)
    (active : Public (A ++ [b]) A.length) (cap : ActualCap A.length b (Phys.body E o))
    (se : Sealed A (forest (b::(Phys.body E o).cols))) (top : Tops (A.length+1) (Phys.body E o)) :
    execute A b (Phys.body E o) = some [] ∧ Finished A b (Phys.body E o) [] ∧
    ∀ B c F i, Place (A ++ [b]).length (Phys.body E o) B c F → Exit (A ++ [b] ++ B) c i A.length →
      F < shift A.length ((A ++ [b] ++ B).length-A.length) (Phys.body E o) := by
  have h := native std st get active cap se top
  have run := execute_native std st get h.entry.closed
  refine ⟨run,HistRun.complete h run (by simp),?_⟩
  intro B c F i v e
  obtain ⟨y,t,f,r,u⟩ := actual_place st get (List.prefix_refl _) v
  exact u.trans_lt (exits std t f r e)

end R5Z.HistStart
