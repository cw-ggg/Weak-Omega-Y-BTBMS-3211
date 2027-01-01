import R5ZBTLedger
import R5ZBTProjection

/-! 逆向处理时的冻结上界。历史按入口价保存，在复制完整费用时只对目标查询作改号。 -/
set_option autoImplicit false
namespace R5Z.BT
open BTBMS Scan Closure

/-- 所有字都能在 x 作为真实宿主的相对价坐标下表示。 -/
def Early (x : ℕ) (s : List Key) : Prop := ∀ h ∈ s, ∃ H, h = relKey x H

theorem earlyKeys (x : ℕ) (c : Column) : Early x (keys (priceRow x c)) := by
  intro h m
  simp [keys,priceRow] at m
  obtain ⟨p,H,_,rfl⟩ := m
  exact ⟨H,rfl⟩

theorem early_fixed {x u : ℕ} (d : ℕ) (h : x ≤ u) {s : List Key} (a : Early x s) :
    s.map (kappa u d 1) = s := by
  apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
  intro k m
  obtain ⟨H,rfl⟩ := a k m
  exact kappa_fix u d 1 x h H

theorem time_iff {x u : ℕ} (d : ℕ) (h : x ≤ u) {s : List Key} (a : Early x s)
    (Q : List Key) : s ≤ Q.map (kappa u d 1) ↔ s ≤ Q := by
  have hh := list_map_lt_iff (S := Set.univ) ((kappa_strictMono u d 1).strictMonoOn Set.univ)
    (l₁ := Q) (l₂ := s) (fun _ _ => trivial) (fun _ _ => trivial)
  rw [early_fixed d h a] at hh
  rw [← not_lt,← not_lt,hh]

/-- 查询原始实列，原来不使用这些间隙号的根保留同一个物理游标。 -/
theorem pos_copy {x u : ℕ} (d : ℕ) (h : x ≤ u) (c : Column) (Q : List Key) :
    pos (priceRow x c) (Q.map (kappa u d 1)) = pos (priceRow x c) Q := by
  have a := cursor_map (kappa_strictMono u d 1) (keys (priceRow x c)) Q
  rw [early_fixed d h (earlyKeys x c)] at a
  exact a

/-- 整件复制时，目标列收的全额同样按 κ 改号。 -/
theorem amount_move {u z : ℕ} (d : ℕ) (h : u ≤ z) (c : Column) :
    amount (priceRow (z+d) (Tree.mapCol (shiftVal u d) c)) =
      (amount (priceRow z c)).map (kappa u d 1) := by
  unfold amount
  rw [← nu_map (kappa_strictMono u d 1)]
  congr 1
  simp only [keys,priceRow,mapCol_eq_map,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro a _
  simpa only [one_mul,shift] using relKey_shift u d 1 z h a.2

/-- 对已保存的各次真动作，只取键不超过 Q 的记录。 -/
def history (A : Forest) (log : List (List Key × Forest)) (Q : List Key) : Forest :=
  ((log.filter (fun e => decide (e.1 ≤ Q))).getLast?.map Prod.snd).getD A

theorem frozen {x u : ℕ} (d : ℕ) (h : x ≤ u) (A : Forest) (log : List (List Key × Forest))
    (early : ∀ e ∈ log, Early x e.1) (Q : List Key) :
    history A log (Q.map (kappa u d 1)) = history A log Q := by
  have eq : log.filter (fun e => decide (e.1 ≤ Q.map (kappa u d 1))) =
      log.filter (fun e => decide (e.1 ≤ Q)) := by
    apply List.filter_congr
    intro e he
    simp only [time_iff d h (early e he) Q]
  rw [history,eq]; rfl

theorem gap_comp {x u z : ℕ} (d : ℕ) (hx : x ≤ u) (hu : u ≤ z) (A : Forest) :
    shift u d (shift x (z-x) A) = shift x (z+d-x) A := by
  unfold shift
  rw [treeMap_map]
  congr 1
  funext p
  simp only [Function.comp_apply,shiftVal]
  split_ifs <;> omega

/-- (6.8) 的整价复制情形。z 的原后体可以任意大到所给上界，无须为空或最低链。 -/
theorem history_copy {x u z : ℕ} (d : ℕ) (hx : x ≤ u) (hu : u ≤ z) (A V : Forest)
    (log : List (List Key × Forest)) (early : ∀ e ∈ log, Early x e.1) (c : Column)
    (bound : V ≤ shift x (z-x) (history A log (amount (priceRow z c)))) :
    shift u d V ≤ shift x (z+d-x) (history A log
      (amount (priceRow (z+d) (Tree.mapCol (shiftVal u d) c)))) := by
  rw [amount_move d hu,frozen d hx A log early,← gap_comp d hx hu]
  exact shift_le_shift_D3 u d bound

/-- 反过来，首次旧号落在目标后体里时，未补全上取恰好保留原时点的比较。 -/
theorem history_project {x u z : ℕ} (hx : x ≤ u) (hu : u ≤ z) (A V : Forest)
    (log : List (List Key × Forest)) (early : ∀ e ∈ log, Early x e.1) (Q : List Key) :
    project u V ≤ shift x (z-x) (history A log Q) ↔
      V ≤ shift x (z+1-x) (history A log (Q.map (kappa u 1 1))) := by
  rw [project_le,gap_comp 1 hx hu,frozen 1 hx A log early]

end R5Z.BT
