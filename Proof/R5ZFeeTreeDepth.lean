import R5ZFeeTreeSquare
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Series.Figure.Affine (num)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q f m i j u v k : ℕ} {h g H : Addr} {σ : Atlas}
variable {x y d n : ℕ}

def path (A : Table) (i : ℕ) := (List.range i).filter fun x => decide (A.BelowCol x i)
def depth (A : Table) (i : ℕ) := (path A i).length

theorem mem_path : x ∈ path A i ↔ A.BelowCol x i := by
  rw [path,List.mem_filter,decide_eq_true_eq,List.mem_range]
  exact and_iff_right_of_imp (fun h => h.left)

theorem depth_lt (h : A.BelowCol x y) : depth A x < depth A y := by
  have z : x∉path A x := fun t => lt_irrefl x (mem_path.mp t).left
  have p : (x :: path A x).Nodup := List.nodup_cons.mpr ⟨z,List.nodup_range.filter _⟩
  have w : x :: path A x ⊆ path A y := by
    intro i k
    rw [mem_path]
    rcases List.mem_cons.mp k with rfl|e
    · exact h
    exact (mem_path.mp e).trans h
  exact (p.subperm w).length_le

theorem depth_same (e : A.Same B n) (l : i < n) : depth A i = depth B i := by
  unfold depth path
  apply congrArg List.length
  apply List.filter_congr
  intro x _
  have h : A.BelowCol x i ↔ B.BelowCol x i := exists_congr fun _ => e l
  simp only [h]

theorem depth_move {f : ℕ → ℕ} (r : Retain A B f n) (b : i < n) : depth B (f i) = depth A i := by
  have p : path B (f i) = (path A i).map f := by
    apply List.Pairwise.eq_of_mem_iff (List.pairwise_lt_range.filter _)
      ((List.pairwise_lt_range.filter _).map _ (fun _ _ t => r.strict t))
    intro x
    change x ∈ path B (f i) ↔ x ∈ (path A i).map f
    rw [mem_path,List.mem_map]
    constructor
    · rintro ⟨_,h⟩
      obtain ⟨j,g,y,rfl,_⟩ := r.only b h
      exact ⟨_,mem_path.mpr ⟨_,y⟩,rfl⟩
    rintro ⟨j,h,rfl⟩
    exact ⟨_,r.carry b (mem_path.mp h).choose_spec⟩
  rw [depth,depth,p,List.length_map]

theorem parent_move (r : Retain A B (push x d) n) (l : i < n) :
    parents B (push x d i) = (parents A i).map (push x d) := by
  letI : Std.Antisymm Asc := ⟨fun _ _ h e => (lt_asymm h e).elim⟩
  letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
  have p : FeeStar.rows B (push x d i) = (FeeStar.rows A i).map (move x d) := by
    apply List.Pairwise.eq_of_mem_iff (rows_asc _ _) ((rows_asc _ _).map _ (fun _ _ t => shiftMono x d t))
    rintro ⟨g,k⟩
    rw [mem_rows,List.mem_map]
    constructor
    · intro y
      obtain ⟨j,h,t,rfl,rfl⟩ := r.only l y.1
      exact ⟨(h,j),mem_rows.mpr ⟨t,fun ⦃_⦄ w => r.strict.le_iff_le.mp (y.2 (r.carry l w))⟩,rfl⟩
    rintro ⟨⟨h,j⟩,t,y⟩
    cases y
    have w := mem_rows.mp t
    refine ⟨r.carry l w.1,?_⟩
    intro k z
    obtain ⟨m,H,v,rfl,e⟩ := r.only l z
    obtain rfl := (Addr.strict r.strict).injective e
    exact r.strict.monotone (w.2 v)
  rw [←rows_parents,←rows_parents,p,List.map_map,List.map_map];rfl
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
