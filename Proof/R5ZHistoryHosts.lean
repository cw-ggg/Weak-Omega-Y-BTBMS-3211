import R5ZHistoryLow
/-! 同一实际栈上只让已改动的宿主接受低额查询。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {w p q z x i : ℕ} {A S B R T U : Stack} {a b c l : Column} {Q : List Key}

def Compatible (S T : Stack) := S.length = T.length ∧
  ∀ p < S.length, ∀ Q, Noninc Q → Q ≤ two →
    PhysBT.send (PhysBT.read S p) Q = PhysBT.send (PhysBT.read T p) Q

theorem aligned_compatible (A : Stack) (r : Aligned w B U) :
    Compatible (A ++ B.map (move w 1)) (A ++ U) := by
  have l := r.length_eq
  refine ⟨by simp [l],?_⟩
  intro p h Q n lo
  rcases lt_or_ge p A.length with k|k
  · rw [PhysBT.read,PhysBT.read,List.getElem?_append_left k,List.getElem?_append_left k]
  rw [List.length_append,List.length_map] at h
  have u : p-A.length < B.length := by omega
  have v := u.trans_eq l
  rw [PhysBT.read,PhysBT.read,List.getElem?_append_right k,List.getElem?_append_right k,
    List.getElem?_map,List.getElem?_eq_getElem u,List.getElem?_eq_getElem v]
  exact send_shared n (r.get u v) _ (.inr lo)

/-- 只约束更新过而且可能实际向其查询的列。 -/
def Shield (S T : Stack) (c : Column) (i : ℕ) :=
  ∀ y < S.length, S[y]? ≠ T[y]? → two < due (priceRow S.length c) i →
    PhysBT.parent (priceRow S.length c) i ≠ some y ∧
    ∀ p, y < p → p < S.length →
      PhysBT.send (PhysBT.read S p) (due (priceRow S.length c) i) ≠ some y

theorem shield_shape (v : ∀ y < S.length, S[y]? ≠ T[y]? → HostShape y c ∧
    ∀ p, y < p → p < S.length → HostShape y (S[p]?.getD [])) (i : ℕ) : Shield S T c i := by
  intro y l ne h
  obtain ⟨a,b⟩ := v y l ne
  exact ⟨fun q => h.not_ge (host_due a q), fun p l k q => h.not_ge
    (send_host (b p l k) (cutQuery_noninc _ _) q)⟩

theorem compatible_walk (r : Compatible S T) (u : Shield S T c i)
    (l : p < S.length) (k : two < due (priceRow S.length c) i → S[p]? = T[p]?)
    (v : Walk S (due (priceRow S.length c) i) x p) : Walk T (due (priceRow S.length c) i) x p := by
  induction v with
  | stop => exact .stop
  | @next p q f g _ ih =>
    refine .next f ?_ (ih (f.trans l) (fun h => by
      by_contra ne; exact (u q (f.trans l) ne h).2 p f l g))
    rcases lt_or_ge two (due (priceRow S.length c) i) with a|a
    · rw [PhysBT.read,← k a];exact g
    rw [← r.2 _ l (due (priceRow S.length c) i) (cutQuery_noninc _ _) a];exact g

theorem shield_exit (r : Compatible S T) (u : Shield S T c i) (same : PhysBT.read S x = PhysBT.read T x)
    (e : Exit S c i x) : Exit T c i x := by
  obtain ⟨p,a,l,w,y,z⟩ := e
  rw [Exit,← r.1,← same]
  exact ⟨p,a,l,compatible_walk r u l (fun h => by
    by_contra ne; exact (u _ l ne h).1 a) w,y,z⟩

end R5Z.History
