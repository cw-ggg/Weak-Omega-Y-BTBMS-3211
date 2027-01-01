import R5ZFailureNative
import R5ZOYIssuer
/-! §10.5 真正越界以前目标不能退出底树，紧后首格至少覆盖原来的强制要求。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Z.Failure
open OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A : Table} {h : Addr} {q d j i : ℕ}

theorem First.front (w : First A q d j) (b : A h q (q+1)) :
    A (h.map (push q d)) (q+d) (q+d+1) := by
  obtain ⟨B,s,e,v⟩ := w.over.failed
  have t := w.over.start
  have y := s.carry (by omega : q+1 < j+1) b
  rw [push_at,push_right (Nat.le_succ _)] at y
  rw [show q+d+1 = q+1+d by omega]
  rcases lt_or_eq_of_le (by omega : q+1 ≤ j) with r|r
  · exact (e (by omega : q+1+d < j+d)).mp y
  subst j
  by_contra bad
  obtain ⟨k,g,l,u,_⟩ := v.1 (by omega : q+d < q+1+d) y bad
  omega

theorem First.next (w : First A q d j) (o : A.Ordered) (b : A h q (q+d)) :
    A h q (q+1) ∧ A (h.map (push q d)) (q+d) (q+d+1) := by
  suffices A h q (q+1) from ⟨this,w.front this⟩
  have g := w.over.width
  rcases lt_or_eq_of_le (by omega : q+1 ≤ q+d) with l|l
  · by_contra bad
    obtain ⟨k,g,a,c,_⟩ := o l (Nat.lt_succ_self _) b bad
    omega
  rw [l];exact b

theorem First.branch (w : First A q d j) (o : A.Ordered) (b : A.BelowCol q (q+d)) :
    A.BelowCol (q+d) (j+d) := by
  have y := w.over.start
  have t := (w.within o).2
  have inside : ∀ i, q < i → i ≤ j → A.BelowCol q i :=
    fun _ l u => OY.interval o (.inr b) l (by omega)
  obtain ⟨h,r⟩ := inside j y le_rfl
  obtain ⟨B,s,e,v⟩ := w.over.failed
  have c := s.carry (Nat.lt_succ_self _) r
  rw [push_at,push_right y.le] at c
  by_cases a : A (h.map (push q d)) (q+d) (j+d)
  · exact ⟨_,a⟩
  obtain ⟨k,g,l,u,m,_⟩ := v.1 (by omega : q+d < j+d) c a
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ k)
  obtain ⟨p,k⟩ := inside i (by omega) (by omega)
  have w := s.carry (by omega : i < j+1) k
  rw [push_at,push_right (by omega : q ≤ i)] at w
  exact BelowCol.trans ⟨_,(e u).mp w⟩ ⟨_,m⟩

theorem First.all_inside (w : First A q d j) (o : A.Ordered) (b : A h q (q+d))
    (l : q+d < i) (t : i ≤ j+d) : A.BelowCol (q+d) i :=
  OY.interval o (.inr (w.branch o ⟨h,b⟩)) l t

/-- 如果落点到根的一整段间隙完全没有边，真正的控制是连续同胞方向的比较。
    一旦有一条边，最大返回迫使本根也有边。 -/
theorem First.hook (w : First A q d j) (o : A.Ordered) : A.Hook q (q+d) := by
  rintro i l ⟨g,v⟩
  have p : Loc A (push q d q) g := by rw [push_at]; exact Table.dest v
  have s := w.over.prior
  obtain ⟨h,u,m⟩ := s.round w.over.start p
  exact ⟨h,(w.last o).bound o u l v ((m.iff_le s.strict (Table.valid v)).mp (raised _ q d))⟩

end R5Z.Failure
