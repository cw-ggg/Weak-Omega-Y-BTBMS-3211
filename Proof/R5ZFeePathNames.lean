import R5ZFeePublicMove
/-! 旧次行名表在实际公用列上的定义。每个实付转父必须落在这条有限表内。 -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
namespace R5Z.Fee
open Classical OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {H h g b : Addr} {x q d i j v m r n : ℕ}
local notation "μ" => push q d

def pathOf (A : Table) (x : ℕ) := (List.range x).filter fun i => decide (enabled A x i)

theorem path_mem : i ∈ pathOf A x ↔ i < x ∧ enabled A x i := by
  rw [pathOf,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem path_sorted (A : Table) (x : ℕ) : (pathOf A x).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem path_move (w : Window A B q d h) (p : 2 ≤ q) (e : q = 2 → publicRow ≤ h)
    (a : Anchors A) (k : q < x) (l : x ≤ q+d) (z : A publicRow 2 x) :
    (pathOf B (x+d)).filter (fun i => decide (i < q ∨ q+d ≤ i)) = (pathOf A x).map (μ) := by
  apply List.Pairwise.eq_of_mem_iff ((path_sorted _ _).filter _)
    ((path_sorted _ _).map _ (fun _ _ u => pushMono q d u))
  intro i
  rw [List.mem_filter,path_mem,decide_eq_true_eq,List.mem_map]
  have u (j : ℕ) : μ j < x+d ↔ j < x := by
    rw [← push_right k.le (d:=d)];exact (pushMono q d).lt_iff_lt
  constructor
  · rintro ⟨⟨y,v⟩,s⟩
    obtain ⟨j,rfl⟩ : ∃ j, μ j = i := by
      rcases s with t|t
      · exact ⟨i,push_left t⟩
      exact ⟨i-d,by rw [push_right (by omega : q ≤ i-d)];omega⟩
    exact ⟨_,path_mem.mpr ⟨(u _).mp y,(enabled_copy w p e a k l z).mp v⟩,rfl⟩
  rintro ⟨j,b,rfl⟩
  obtain ⟨y,v⟩ := path_mem.mp b
  exact ⟨⟨(u _).mpr y,(enabled_copy w p e a k l z).mpr v⟩,no_gap q d j⟩

theorem Anchors.at_public (s : Anchors A) (o : A.Ordered) (v : A h i x) (a : secondRow < h) :
    publicRow ≤ h ∧ 2 ≤ i := by
  have y : 2 ≤ i := by
    by_contra! e;rcases s.early o v e with rfl|rfl
    · exact first_lt.not_gt a
    exact lt_irrefl _ a
  refine ⟨?_,y⟩
  clear y
  induction h generalizing i x with
  | sky => exact Addr.le_sky _
  | tip P k d ih =>
    have z : 2 ≤ k := by
      by_contra! e;rcases s.early o (show A (P.tip k d) k x from Table.root v) e with u|u
      · exact a.not_ge (u.trans_le first_lt.le)
      exact a.ne u.symm
    rcases (Table.loc v).prefix with rfl|p
    · rcases z.eq_or_lt with rfl|t
      · rcases Nat.eq_zero_or_pos d with rfl|t
        · exact le_rfl
        exact (Addr.tip_right _ _ t).le
      exact (Addr.tip_left _ t _ _).le
    have u := (s.positive o p (Nat.zero_lt_of_lt ((Addr.permits_iff (Table.pos p)).mp (Table.valid v).2.2)))
    have g := ih p u.1
    have ne : publicRow ≠ P := by
      intro f
      have v := (Addr.permits_iff (Table.pos p)).mp (Table.valid v).2.2
      rw [← f] at v;exact Nat.not_lt_zero _ v
    exact (Addr.lt_tip (show publicRow.Valid from ⟨trivial,Nat.zero_le _,trivial⟩)
      (u.2.trans_lt (Table.lt p)) (g.lt_of_ne ne) d).le

theorem Anchors.supplied (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 x)
    (v : A h i x) (a : secondRow < h) : A secondRow i x ∧ i ∈ pathOf A x := by
  obtain ⟨u,y⟩ := s.at_public o v a
  have w := Table.trans s.second.bit z public_lt.le
  have b := Table.lower v ((Table.localize v (show secondRow.q ≤ i by change 1 ≤ i;omega) a.le).mpr w) a.le
  refine ⟨b,path_mem.mpr ⟨Table.lt v,?_⟩⟩
  rcases y.eq_or_lt with rfl|t
  · exact .inl rfl
  exact .inr ⟨(Table.branch v t u).mp z,b⟩

theorem Anchors.enter (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 x)
    (v : A h x j) (a : secondRow < h) : A publicRow 2 j := Table.trans z v (s.at_public o v a).1

theorem restore_path (v : A h x j) (a : secondRow ≤ h) (l : i < x) (m : i ∈ pathOf A j) :
    i ∈ pathOf A x := by
  refine path_mem.mpr ⟨l,?_⟩
  rcases (path_mem.mp m).2 with rfl|⟨t,u⟩
  · exact .inl rfl
  exact .inr ⟨t,(Table.branch v l a).mp u⟩
end
end R5Z.Fee
