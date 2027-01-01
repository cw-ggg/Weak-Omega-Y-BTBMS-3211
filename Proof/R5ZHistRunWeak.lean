import R5ZHistRunFill
/-! 以宿主首裸起首的普通弱尾。只查这类原件没有当前要找的旧号。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {w z p q : ℕ} {A B P U R T : Stack} {a b c l : Column} {H V J K G : Forest}

def Weak (w z : ℕ) (V : Forest) :=
  ∀ P c G, Place z V P c G → ∀ p H, (p,H) ∈ c → H.cols.head? = some [(z+P.length,Tree.empty)] →
    ∀ e ∈ gword H, BT.parent e ≠ ↑w

theorem weak_inner (u : Weak w z (forest (P ++ a::R))) (m : (p,H) ∈ a) :
    Weak w (z+P.length+1) H := by
  intro U c G v q V e k
  apply u _ _ _ (inside R m v) _ _ e
  rw [show z + (P ++ [a] ++ U).length = z+P.length+1+U.length by simp;omega]
  exact k

theorem hit_nonempty (k : Hit w H J) : J ≠ Tree.empty := by
  cases k <;> simp [lastBit,forest,Tree.empty]

theorem hit_head (k : Hit w H J) (lt : w < z) (h : J.cols.head? = some [(z,Tree.empty)]) :
    H.cols.head? = some [(z+1,Tree.empty)] := by
  have same {a : Column} {P R : Stack} (e : (P ++ [a]).head? = some [(z,Tree.empty)])
      (ne : a ≠ [(z,Tree.empty)]) : (P.map (move w 1) ++ R).head? = some [(z+1,Tree.empty)] := by
    cases P with
    | nil => exact (ne (Option.some.inj e)).elim
    | cons b P =>
      have y : b = [(z,Tree.empty)] := Option.some.inj e
      rw [y,List.map_cons,List.cons_append,List.head?_cons]
      simp [move,mapCol_eq_map,shiftVal,lt.le,Tree.empty,Tree.map,Tree.mapCols]
  cases k with
  | here P l H c R =>
    apply same h
    intro e
    have y := (List.append_singleton_inj.mp (show l ++ [(w,Tree.empty)] = [] ++ [(z,Tree.empty)] from e)).2
    exact lt.ne (Prod.mk.inj y).1
  | @inside F K P l p c R k =>
    apply same h
    intro e
    have y := (List.append_singleton_inj.mp (show l ++ [(p,K)] = [] ++ [(z,Tree.empty)] from e)).2
    exact hit_nonempty k (Prod.mk.inj y).2

theorem skipped (lt : w < z) (a : Formed H) (v : Skip z (project w H))
    (u : H.cols.head? = some [(z+1,Tree.empty)] → ∀ e ∈ gword H, BT.parent e ≠ ↑w) :
    H = shift w 1 (project w H) := by
  rcases crop w a with ⟨F,rfl⟩|⟨J,k⟩
  · rw [project_shift]
  rw [k.project] at v
  obtain ⟨T,e,Y,y,_,r⟩ := k.layout 0
  change gword H = _ at r
  exact (u (hit_head k lt (v.resolve_left (hit_nonempty k))) e (by rw [r];simp) y).elim

/-- 真补全的最后一层必经过 Horizontal，且只能在空体或真正的弱尾跳过内层。 -/
theorem final_split (h : Closes A (lastBit P l p J) G) :
    ∃ K, ((Skip (A.length+P.length) J ∧ K = J) ∨
        Closes (A ++ P ++ [l ++ [(p,K)]]) J K) ∧ Horizontal A P (l ++ [(p,K)]) G := by
  generalize t : lastBit P l p J = F at h
  cases h with
  | empty => simp [lastBit,forest,Tree.empty] at t
  | flat off r =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Protect.bit_same t
    exact ⟨_,.inl ⟨off,rfl⟩,r⟩
  | deep off a r =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Protect.bit_same t
    have k := public_send (A ++ P).length p l [] (Forest.empty_lt (fun e => off (.inl e))) a.ext
    exact ⟨_,.inr (same_close ((Agree.refl _).snoc k) a),r⟩

end R5Z.HistRun
