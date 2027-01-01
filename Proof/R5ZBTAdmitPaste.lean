import R5ZBTAdmitFront
set_option maxHeartbeats 1600000
namespace R5ZBTAdmit
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZPaste
open R5WReselectReview (Cut)
variable {A B d E : Forest} {a c o : ColAddr} {x y : Cut} {i j k n p q : ℕ} {u : Column}

/-- 一步越界必须发生在一顶上升帽，且其核比较失败。 -/
theorem missed_cap (l : InL E) (m : Miss E y) :
    ∃ c k p, IsUpward E c k p ∧ litCap E c k p = y.val.val ∧
      ¬ Success (litCap E c k p) (localSuffix E c) := by
  obtain ⟨u,w⟩ := m
  rw [step_eq] at w
  have b := std_inL y.val.property
  have ne : y.val.val ≠ Tree.empty := fun e => not_lt_empty_E5 E (by rw [← e];exact u)
  have h := R5PointAnchor.expand y (mu E+1)
  have nd : y.val.val.cols.getLast? ≠ some [] := by
    intro e
    rw [expand_deletion ((stepKind_deletion_iff _).mpr e)] at h
    rw [← Option.some.inj h] at w
    apply w.not_ge
    apply le_of_lt_append_empty
    obtain ⟨cs,g⟩ := List.getLast?_eq_some_iff.mp e
    rw [Tree.cols,g,List.dropLast_concat,← g,node_cols];exact u
  have small {n : ℕ} {F : Forest} (k : n ≤ mu E+1) (f : expand y.val.val n = some F) : F < E := by
    rcases k.eq_or_lt with rfl|r
    · rw [Option.some.inj (f.symm.trans h)];exact w
    exact (expand_strictMono b nd ne r f h).trans w
  obtain ⟨kind,z⟩ := Option.isSome_iff_exists.mp (stepKind_isSome ne b.1 b.2.1)
  cases kind with
  | deletion => exact (nd ((stepKind_deletion_iff _).mp z)).elim
  | special =>
    obtain ⟨_,_,_,k,f,q⟩ := special_cover b l z u
    exact (lt_asymm q (small k f)).elim
  | ordinary =>
    obtain ⟨sd,r⟩ := Option.isSome_iff_exists.mp (stopData_of_stepKind z (by decide))
    have one := R5PointAnchor.expand y 1
    obtain ⟨up,cap⟩ := ordinary_cap_of_between b z r one (small (by omega) one) u
    refine ⟨_,_,_,up,cap,?_⟩
    intro v
    obtain ⟨_,_,_,k,f,q⟩ := covers_bound l.2.1 up (by rw [cap];exact b) v
    rw [cap] at f
    exact lt_asymm q (small k f)

theorem no_miss (s : Strong x.val.val) (t : Supplied d) (r : best d < adjoin x.val.val d)
    (fr : (double x.val.val).cols <+: y.val.val.cols) : ¬ Miss (adjoin x.val.val d) y := by
  intro m
  obtain ⟨c,k,p,u,f,n⟩ := missed_cap (valid s t) m
  exact n (front_success s t r u (by rw [f];exact std_inL y.val.property) (by rw [f];exact fr))

/-- 任意有供应的双裸，在满足次序和材料严格界的任一原生强起点均可安装。 -/
theorem pasting (t : Supplied d) : Pasting d := by
  intro x s l r
  by_contra f
  obtain ⟨y,u,m⟩ := front_miss t.1 s l r f
  exact no_miss s t r u m

theorem install_iff (s : Strong x.val.val) (p : DoubleBlock d) :
    Native (adjoin x.val.val d) ↔ Supplied d ∧ (∀ b ∈ doubles x.val.val, d ≤ b) ∧
    best d < adjoin x.val.val d := by
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨h,f⟩ := install s p e
    refine ⟨supplied_iff.mpr ⟨p,x,y,h⟩,?_,by rw [e];exact best_strict p h⟩
    have q := R5ZFan.sorted ((strong_raw _).mp h.2.1.1).1
    rw [f,List.pairwise_append] at q
    exact fun b m => q.2.2 _ m _ (List.mem_singleton_self _)
  rintro ⟨t,l,r⟩
  exact pasting t x s l r
end R5ZBTAdmit
