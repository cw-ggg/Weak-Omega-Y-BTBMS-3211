import R5ZHistRunSeries
/-! §6.4 任意长一根升序回收。全程不要求办理历史、不要求生成片段标准。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x i : ℕ} {A B P : Stack} {a b c : Column} {D G V F E J : Forest} {s Q : List Key}
    {t u : Patch} {L : Log} {K : Menu} {U : List Patch} {r : ColAddr}

/-- 只用旧表上原有的未豁免比较。对 x 只取低于第一道实际增长门的额。 -/
def Initial (A : Stack) (b : Column) (D : Forest) (s : List Key) :=
  ∀ B c F i, Place (A ++ [b]).length D B c F → Exit (A ++ [b] ++ B) c i A.length →
    due (priceRow (A ++ [b] ++ B).length c) i < s →
    F ≤ shift A.length ((A ++ [b] ++ B).length-A.length) D

theorem original_before (h : Host A b) (w : Write A b t) (eq : t.before = D)
    (steps : Undoes A.length D L) (early : ∀ e ∈ L, Early A.length e.1) (old : Initial A b D t.fee) :
    Before A b D L t := by
  intro U c F i v e l
  have sel := w.read.selection
  rw [eq] at sel
  obtain ⟨H,k,le⟩ := selected_place sel v
  have g := old _ _ _ i k
  rw [← List.append_assoc,← List.append_assoc] at g
  have u := push_exit h.sound w.key.1 t.kept e
  rw [shiftVal,if_neg (by omega)] at u
  have r := le.trans (g u (push_due w.key.1 t.kept l))
  exact strip_space h.sound w.key.1 le_rfl early (r.trans (shift_le_shift_D3 _ _ (steps.bound _)))

theorem inverse (h : Start A b D) (run : execute A b D = some U) (q : ∀ t ∈ U, Check A b t)
    (cost : ∀ t ∈ U, Prices A.length t.new) (next : U.IsChain (Following A b))
    (entrance : ∀ t T, U = t::T → Initial A b D t.fee ∧ AtCrown A b t) :
    ∀ t ∈ U, Returns A b D (log A.length U) t.new := by
  have f := complete h run q
  apply all_of_first f h.host run next cost
  intro t T e
  have m : t ∈ U := by rw [e];exact List.mem_cons_self
  have w := (f.trace.each _ m).1
  obtain ⟨a,y⟩ := entrance _ _ e
  rw [e] at run
  exact f.push h.host m (cost _ m) (original_before h.host w (first run) f.trace.moves.undo f.trace.moves.early a)
    (from_crown h.host w y)

theorem native_inverse (std : IsStd E) (st : StackAt E r A) (get : E.colAt r = some b)
    (active : Public (A ++ [b]) A.length) (cap : ActualCap A.length b (Phys.body E r))
    (se : Sealed A (forest (b::(Phys.body E r).cols))) (top : Tops (A.length+1) (Phys.body E r))
    (run : execute A b (Phys.body E r) = some U) (q : ∀ t ∈ U, Check A b t)
    (cost : ∀ t ∈ U, Prices A.length t.new) (next : U.IsChain (Following A b)) :
    ∀ t ∈ U, Returns A b (Phys.body E r) (log A.length U) t.new := by
  have h := native std st get active cap se top
  apply all_of_first (complete h run q) h.host run next cost
  intro t T e
  rw [e] at run q cost ⊢
  have c := cost _ List.mem_cons_self
  exact fun _ _ _ _ => first_projection std st get active cap se top run q c.siblings c.switch

end R5Z.HistRun
