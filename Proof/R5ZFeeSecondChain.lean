import R5ZFeeMeasured
/-! §4.1 次行付款父本身公用。次行名表是沿真实付款父逐次取前缀得到的唯一有序表。 -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
namespace R5Z.Fee
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {A B : Table} {H h g b : Addr} {x q d i j v m r n : ℕ}

theorem Anchors.second_public (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 x)
    (w : A secondRow i x) (l : 2 < i) : A publicRow 2 i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_contra no
    obtain ⟨k,h,t,u,p,e⟩ := Table.order w l z no
    have a : secondRow < h := lt_of_not_ge (fun b => e ((Table.branch w u b).mpr p))
    have b := (s.at_public o p a).1
    have y : A secondRow 1 i := Table.source w (show 1 < i by omega)
    have v := Table.lower p ((Table.localize (g:=secondRow) p (show 1 ≤ k by omega) a.le).mpr y) a.le
    exact no (Table.trans (ih k u ((Table.branch w u le_rfl).mpr v) t) p b)

theorem Anchors.path_iff (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 x) :
    i ∈ pathOf A x ↔ 2 ≤ i ∧ A secondRow i x := by
  rw [path_mem]
  constructor
  · rintro ⟨_,rfl|⟨t,b⟩⟩
    · exact ⟨le_rfl,Table.lower z (Table.dest s.second.bit) public_lt.le⟩
    exact ⟨(Table.lt t).le,b⟩
  rintro ⟨u,t⟩
  exact ⟨Table.lt t,u.eq_or_lt.elim (fun e => .inl e.symm) (fun e => .inr ⟨s.second_public o z t e,t⟩)⟩

theorem path_before (e : i ∈ pathOf A x) :
    (pathOf A x).filter (fun t => decide (t < i)) = pathOf A i := by
  apply List.Pairwise.eq_of_mem_iff ((path_sorted _ _).filter _) (path_sorted _ _)
  intro j
  rw [List.mem_filter,path_mem,path_mem,decide_eq_true_eq]
  obtain ⟨u,t⟩ := path_mem.mp e
  have b (v : j < i) : enabled A x j ↔ enabled A i j := by
    rcases t with rfl|⟨_,w⟩
    · have n : ¬A publicRow 2 j := fun y => (Table.lt y).not_ge v.le
      simp [enabled,n]
    rw [enabled,enabled,Table.branch w v le_rfl]
  exact ⟨fun y => ⟨y.2,(b y.2).mp y.1.2⟩,fun y => ⟨⟨y.1.trans u,(b y.1).mpr y.2⟩,y.1⟩⟩

theorem Anchors.chain (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 x)
    (p : Pays (col A x) secondRow i) : publicAt A i ∧ pathOf A x = pathOf A i ++ [i] := by
  have l := p.2 (Table.lower z (Table.dest s.second.bit) public_lt.le)
  have e := (s.path_iff o z).mpr ⟨l,p.1⟩
  refine ⟨(path_mem.mp e).2.elim Or.inl (fun y => .inr y.1),?_⟩
  have sorted : (pathOf A i ++ [i]).Pairwise (· < ·) := List.pairwise_append.mpr
    ⟨path_sorted _ _,by simp,fun _ y _ k => by obtain rfl := List.mem_singleton.mp k;exact (path_mem.mp y).1⟩
  apply List.Pairwise.eq_of_mem_iff (path_sorted _ _) sorted
  intro j
  rw [List.mem_append,← path_before e,List.mem_filter,decide_eq_true_eq,List.mem_singleton]
  exact ⟨fun y => (p.2 ((s.path_iff o z).mp y).2).lt_or_eq.imp_left (fun v => ⟨y,v⟩),
    fun y => y.elim And.left (fun t => t.symm ▸ e)⟩

theorem path_root (A : Table) : pathOf A 2 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i t
  obtain ⟨u,rfl|⟨v,_⟩⟩ := path_mem.mp t
  · exact (Nat.lt_irrefl _ u)
  exact (Table.lt v).not_ge u.le

def positionOf (A : Table) (i : ℕ) := (pathOf A i).length

theorem name_index (e : i ∈ pathOf A x) : (pathOf A x).idxOf i = positionOf A i := by
  have t := path_sorted A x
  rw [positionOf,← path_before e]
  generalize pathOf A x = L at t e ⊢
  induction L with
  | nil => contradiction
  | cons a L ih =>
    obtain ⟨v,k⟩ := List.pairwise_cons.mp t
    rcases List.mem_cons.mp e with rfl|y
    · have z : L.filter (fun j => decide (j < i)) = [] :=
        List.filter_eq_nil_iff.mpr (fun j w => by simpa using (v j w).not_gt)
      simp [z]
    have u := v i y
    simp [u.ne,u,ih k y]

theorem name_strict (e : i ∈ pathOf A x) : positionOf A i < positionOf A x := by
  rw [← name_index e]
  exact List.idxOf_lt_length_iff.mpr e
end
end R5Z.Fee
