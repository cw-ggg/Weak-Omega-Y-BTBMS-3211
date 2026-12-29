import R5PointWeakRungs
import R5PointWeakSteps

/-! 所有 k ≥ 3 的第 0 根接缝。 -/
set_option autoImplicit false
namespace R5PointWeak.Seam
open OmegaY OmegaY.PTO OmegaY.Geometry OmegaY.Geometry.Frame OmegaY.Expansion OmegaY.Canonical
open OmegaY.Expansion.Dynamics
set_option maxHeartbeats 1800000

/-- 每个入口按 2 的幂增长，紧随的高列在下一入口上加 k-2。 -/
def pairs (K n : ℕ) := [1,K+2] ++ (List.range n).flatMap fun i => [2*2^i,K+2*(2*2^i)]

theorem y_digits (K n : ℕ) (l : 1 ≤ K) : (child (y K) n).val.val = pairs K n := by
  induction n with
  | zero => rw [y_zero];rfl
  | succ n ih =>
    have pre := next_prefix (y K).val (Nat.le_succ n)
    obtain ⟨w,e⟩ := show (child (y K) n).val.val <+: (child (y K) (n+1)).val.val from pre
    have len := y_width K (n+1) l
    rw [← e,List.length_append,y_width K n l] at len
    obtain ⟨a,w,rfl⟩ := List.exists_cons_of_ne_nil (show w ≠ [] from fun h => by rw [h] at len;simp at len)
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show w.length = 1 by rw [List.length_cons] at len;omega)
    obtain ⟨p⟩ := preparation_total [K+2] 3 (by simp) ok
    have r := next_diagram_run (y K).val (n+2)
    rw [y_values] at r
    have md : diagram (child (y K) (n+2)).val = M p (n+2) :=
      Except.ok.inj (r.symm.trans (p.expandDiagram_eq_spliceMountain_all ok (n+2)))
    have bd := diagram_build (child (y K) (n+2)).val
    rw [md] at bd
    have size := build_size bd
    rw [y_width K _ l] at size
    let x : Fin (ofMountain (M p (n+2))).width := ⟨2+n*2,by change _ < (M p (n+2)).size;omega⟩
    let y' : Fin (ofMountain (M p (n+2))).width := ⟨2+n*2+1,by change _ < (M p (n+2)).size;omega⟩
    obtain ⟨tail,more⟩ := show (child (y K) (n+1)).val.val <+: (child (y K) (n+2)).val.val from
      next_prefix _ (Nat.le_succ _)
    have xa := bottom_val bd (normal p _) x (v:=a) (by
      rw [← more,← e,List.append_assoc]
      change (_ ++ _)[2+n*2]? = _
      rw [← y_width K n l,List.getElem?_append_right (le_refl _),Nat.sub_self];rfl)
    have yb := bottom_val bd (normal p _) y' (v:=b) (by
      rw [← more,← e,List.append_assoc]
      change (_ ++ _)[2+n*2+1]? = _
      rw [← y_width K n l,List.getElem?_append_right (Nat.le_succ _),Nat.succ_eq_add_one,Nat.add_sub_cancel_left];rfl)
    obtain ⟨g,val⟩ := even_cost p l (i:=n) (by omega : n < n+2) x rfl
    have b' := odd_cost p l (i:=n) (by omega : n+1 < n+2) x y' rfl rfl g
    rw [← e,ih,← xa,← yb,b',val]
    simp [pairs,List.range_succ]

theorem y_expand (K n : ℕ) (l : 1 ≤ K) : expand (Y (K+2)) n = .ok (pairs K n) := by
  have h := next_run (y K).val n
  rw [y_values] at h
  exact h.trans (congrArg Except.ok (y_digits K n l))

variable {K t : ℕ}

theorem first (l : 1 ≤ K) : (child (y K) 1).val.val = blocks (K+2) 0 := by
  rw [y_digits K 1 l];rfl

theorem second (l : 1 ≤ K) : (child (y K) 2).val.val = X (K+2) (K+8) := by
  rw [y_digits K 2 l];rfl

noncomputable def entry (K : ℕ) := child (child (y K) 2) 0

theorem entry_values (l : 1 ≤ K) : (entry K).val.val = A (K+2) := by
  change (Dynamics.next (child (y K) 2).val 0).val = _
  rw [next_zero,second l];rfl

theorem entry_zero (l : 1 ≤ K) : child (entry K) 0 = child (y K) 1 := by
  apply Subtype.ext;apply Subtype.ext
  change (Dynamics.next (entry K).val 0).val = _
  rw [next_zero,entry_values l,first l];rfl

theorem extension_path (l : 1 ≤ K) (h : 1 ≤ t ∧ t ≤ K+8) :
    ∃ s : Expr, Dynamics.Path (child (y K) 2).val s ∧ s.val = X (K+2) t :=
  decrease (u:=[K+2,2,K+2+2,4]) (m:=K+8) (second l) h.1 h.2

noncomputable def ext (l : 1 ≤ K) (h : 1 ≤ t ∧ t ≤ K+8) : GeneratedExpr :=
  ⟨(extension_path l h).choose,K+1,(((y_path K).choose_spec.1.trans
    (Dynamics.Path.single _ 2)).trans (extension_path l h).choose_spec.1)⟩

theorem ext_values (l : 1 ≤ K) (h : 1 ≤ t ∧ t ≤ K+8) : (ext l h).val.val = X (K+2) t :=
  (extension_path l h).choose_spec.2

theorem ext_zero (l : 1 ≤ K) (h : 1 ≤ t ∧ t ≤ K+8) : child (ext l h) 0 = entry K := by
  apply Subtype.ext;apply Subtype.ext
  change (Dynamics.next (ext l h).val 0).val = _
  rw [next_zero,ext_values,entry_values l];rfl

open Ordinal

theorem strict (l : 1 ≤ K) (h : 1 ≤ t ∧ t ≤ K+8) :
    b K < rho (child (entry K) 0) ∧ rho (child (entry K) 0) < rho (entry K) ∧
    rho (entry K) < rho (ext l h) ∧ rho (ext l h) ≤ rho (child (y K) 2) ∧
    rho (child (y K) 2) < rho (y K) ∧ rho (y K) < b (K+1) := by
  refine ⟨?_,child_lt _ (by rw [entry_values l];simp [A]) _,?_,
    rho_le_path (extension_path l h).choose_spec.1,child_lt _ (by rw [y_values];simp [Y]) _,?_⟩
  · rw [entry_zero l]
    have mono := (children (u:=[K+2]) (t:=3) (y_values K) (by decide)).1
    have q := mono (show 0 < 1 by decide)
    dsimp at q;rw [y_zero] at q;exact q
  · rw [← ext_zero l h]
    exact child_lt _ (by rw [ext_values];simp [X,A]) _
  · apply (typein_lt_typein Before).mpr
    change (y K).val.val < (root (K+1)).val.val
    rw [y_values,root_values]
    exact List.Lex.cons (.rel (show K+2 < K+1+2 by omega))

theorem entry_lub (l : 1 ≤ K) : (⨆ n, rho (child (entry K) n)) = rho (entry K) :=
  (children (u:=[K+2,2,K+2+2]) (t:=4) (entry_values l) (by decide)).2

theorem ext_lub (l : 1 ≤ K) (h : 1 ≤ t ∧ t ≤ K+8) (gt : 1 < t) :
    (⨆ n, rho (child (ext l h) n)) = rho (ext l h) :=
  (children (u:=[K+2,2,K+2+2,4]) (t:=t) (ext_values l h) gt).2

end R5PointWeak.Seam
