import OneYTruth.OmegaPTO

/-! 无提取弱岩浆 ω-Y 的原生种子与两处接缝。 -/
set_option autoImplicit false
namespace R5PointWeak
open OmegaY OmegaY.PTO Ordinal
open scoped Ordinal

noncomputable abbrev E := b 2

theorem seed_fixed (K : ℕ) : ω ^ b (K+1) = b (K+1) := by
  rw [← Final.scale_eq seven K]
  exact Fair.scale_fixed K

theorem E_fixed : ω ^ E = E := seed_fixed 1
theorem E_type : E = type OneY.Numeric.GeneratedLt := rank_calibration.2

def A (k : ℕ) := [1,k,2,k+2,4]
def X (k t : ℕ) := A k ++ [t]
def Y (k : ℕ) := [1,k,3]
def blocks (k n : ℕ) := [1,k] ++ (List.range (n+1)).flatMap fun i => [2+i,k+2+i]
noncomputable def z (k : ℕ) : ℕ → Ordinal.{0}
  | 0 => b (k-2)
  | n+1 => b (k-2) * ω ^ z k n

end R5PointWeak

namespace R5PointWeak
open OmegaY OmegaY.PTO OmegaY.Expansion OmegaY.Expansion.Dynamics
open OmegaY.Canonical OmegaY.Geometry OmegaY.Geometry.Frame

/-- 末位逐次降一。保留展开的降一前缀，再用真零次展开删去余部。 -/
theorem decrease {s : Expr} {u : List ℕ} {t m : ℕ}
    (e : s.val = (1 :: u) ++ [m]) (p : 0 < t) (l : t ≤ m) :
    ∃ v : Expr, Dynamics.Path s v ∧ v.val = (1 :: u) ++ [t] := by
  induction m, l using Nat.le_induction generalizing s with
  | base => exact ⟨s,.refl _,e⟩
  | succ m h ih =>
    have legal := s.property
    rw [e] at legal
    obtain ⟨_,eq,good⟩ := legal.resolve_left (by simp)
    obtain rfl := (List.cons.inj eq).2
    have hm : 1 < m+1 := by omega
    obtain ⟨a⟩ := preparation_total u _ (fun i hi => good i (by simp [hi])) hm
    have run := next_run s 1
    rw [e] at run
    have pr := a.decremented_prefix_of_expand hm (by decide) run
    rw [Nat.add_sub_cancel] at pr
    obtain ⟨v,r,f⟩ := ih (s:=Dynamics.take (Dynamics.next s 1) ((1::u) ++ [m]).length)
      (List.prefix_iff_eq_take.mp pr).symm
    exact ⟨v,((Dynamics.Path.single s 1).trans (path_take _ _)).trans r,f⟩

theorem bottom_val {l : List ℕ} {M : Mountain} (h : build l = .ok M)
    (n : (ofMountain M).Normal) (x : Fin (ofMountain M).width) {v : ℕ}
    (e : l[x.val]? = some v) : (ofMountain M).value (bottom n x) = v := by
  obtain ⟨c,ec,f⟩ := build_bottom_at h e
  obtain ⟨d,ed,g⟩ := cellAt_ok_iff.mp (cellAt_of_frame_node M (bottom n x))
  change M[x.val]? = some d at ed
  obtain rfl := Option.some.inj (ec.symm.trans ed)
  change c[1]? = _ at g
  unfold bottomValue at f
  rw [g] at f
  exact Option.some.inj f

/-- 第二份的最低行从第 1 列严格上升，故第三项甚至严格大于 k。 -/
theorem seed_two (K : ℕ) : ∃ m : ℕ, K+2 < m ∧
    (child (root (K+1)) 2).val.val = [1,K+2,m] := by
  let s := (child (root (K+1)) 2).val
  have r : expandDiagram [1,K+3] 2 = .ok (diagram s) := next_diagram_run (seed (K+1)) 2
  obtain ⟨w,u⟩ := Public.supply r
  have len : s.val.length = 3 := (build_size (diagram_build s)).symm.trans w
  have pre := next_prefix (seed (K+1)) (show 1 ≤ 2 by decide)
  rw [seed_step] at pre
  obtain ⟨l,hl⟩ := show [1,K+2] <+: s.val from pre
  rw [← hl] at len
  obtain ⟨m,rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 by simp at len; omega)
  let x : Fin (ofMountain (diagram s)).width := ⟨1,by omega⟩
  let y : Fin (ofMountain (diagram s)).width := ⟨2,by omega⟩
  have bnd := ((u.paths (show x < y by exact Nat.lt_succ_self 1) (u.bottom_at x)
    (Nat.zero_le K)).bottom_segment u.normal).smaller
  rw [bottom_val (diagram_build s) u.normal x (v:=K+2) (by rw [← hl];rfl),
      bottom_val (diagram_build s) u.normal y (v:=m) (by rw [← hl];rfl)] at bnd
  exact ⟨m,bnd,hl.symm⟩

theorem y_path (K : ℕ) : ∃ s : Expr, Dynamics.Path (seed (K+1)) s ∧ s.val = Y (K+2) := by
  obtain ⟨m,h,e⟩ := seed_two K
  obtain ⟨s,p,v⟩ := decrease (s:=(child (root (K+1)) 2).val) (u:=[K+2]) (m:=m) e
    (show 0 < 3 by decide) (by omega)
  exact ⟨s,(Dynamics.Path.single _ 2).trans p,v⟩

noncomputable def y (K : ℕ) : GeneratedExpr :=
  ⟨(y_path K).choose,K+1,(y_path K).choose_spec.1⟩

@[simp] theorem y_values (K : ℕ) : (y K).val.val = Y (K+2) := (y_path K).choose_spec.2

end R5PointWeak

namespace R5PointWeak
open OmegaY OmegaY.PTO OmegaY.Expansion OmegaY.Expansion.Dynamics
open Ordinal
open scoped Ordinal
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem seam4 : expand (Y 4) 2 = .ok (X 4 10) := by cbv

theorem seam4_first : expand (Y 4) 1 = .ok (blocks 4 0) := by cbv

theorem seam4_values : (child (y 2) 2).val.val = X 4 10 := by
  apply next_eq_of_run
  rw [y_values]
  exact seam4

theorem seam4_zero : (child (y 2) 0).val = (root 2).val := by
  apply Subtype.ext
  rw [show (child (y 2) 0).val = Dynamics.next (y 2).val 0 from rfl,next_zero,y_values]
  rfl

noncomputable def a4 : GeneratedExpr := child (child (y 2) 2) 0

@[simp] theorem a4_values : a4.val.val = A 4 := by
  change (Dynamics.next (child (y 2) 2).val 0).val = _
  rw [next_zero,seam4_values]
  rfl

theorem x4_path (t : ℕ) (ht : 5 ≤ t ∧ t ≤ 10) :
    ∃ s : Expr, Dynamics.Path (child (y 2) 2).val s ∧ s.val = X 4 t :=
  decrease (u:=[4,2,6,4]) (m:=10) seam4_values (by omega) ht.2

noncomputable def x4 (t : ℕ) (ht : 5 ≤ t ∧ t ≤ 10) : GeneratedExpr :=
  ⟨(x4_path t ht).choose,3,(((y_path 2).choose_spec.1.trans
    (Dynamics.Path.single _ 2)).trans (x4_path t ht).choose_spec.1)⟩

@[simp] theorem x4_values (t : ℕ) (ht : 5 ≤ t ∧ t ≤ 10) : (x4 t ht).val.val = X 4 t :=
  (x4_path t ht).choose_spec.2

theorem x4_zero (t : ℕ) (ht : 5 ≤ t ∧ t ≤ 10) : child (x4 t ht) 0 = a4 := by
  apply Subtype.ext; apply Subtype.ext
  change (Dynamics.next (x4 t ht).val 0).val = _
  rw [next_zero,x4_values,a4_values]
  rfl

theorem strict4 (t : ℕ) (ht : 5 ≤ t ∧ t ≤ 10) :
    E < rho a4 ∧ rho a4 < rho (x4 t ht) ∧ rho (x4 t ht) < rho (y 2) ∧ rho (y 2) < b 3 := by
  refine ⟨(typein_lt_typein Before).mpr ?_,?_,?_,(typein_lt_typein Before).mpr ?_⟩
  · change (root 2).val.val < a4.val.val
    rw [root_values,a4_values]
    decide
  · rw [← x4_zero t ht]
    exact child_lt _ (by rw [x4_values];simp [X,A]) _
  · exact (rho_le_path (s:=child (y 2) 2) (t:=x4 t ht) (x4_path t ht).choose_spec.1).trans_lt
      (child_lt _ (by rw [y_values];simp [Y]) _)
  · change (y 2).val.val < (root 3).val.val
    rw [y_values,root_values]
    decide

theorem x4_lt {t u : ℕ} (ht : 5 ≤ t ∧ t ≤ 10) (hu : 5 ≤ u ∧ u ≤ 10) (h : t < u) :
    rho (x4 t ht) < rho (x4 u hu) := by
  apply (typein_lt_typein Before).mpr
  change (x4 t ht).val.val < (x4 u hu).val.val
  rw [x4_values,x4_values]
  exact List.Lex.append_left (· < ·) (.rel h) _

end R5PointWeak
