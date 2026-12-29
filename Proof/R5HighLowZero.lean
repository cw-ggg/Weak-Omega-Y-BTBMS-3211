import R5HighLowBareDynamics

/-! L₀[n] 有 n+1 个裸头。以第 n 头作控制复制 n 份，故初始秩差已为严格。 -/
set_option autoImplicit false
namespace R5HighLow.Bare
open OmegaY Canonical Geometry Frame Expansion PTO
open TBMSY.BTBMS.NER Relation R5WReselectReview R5WEqualityWindow

def beginRows (n : ℕ) : Rows := [[]] ++ copies 0 1 (List.replicate n 0) [] [] 0 n

theorem start (n : ℕ) : Raw.Step (tree (beginRows n)) (R4Validity.enc (R5TriProbe.A 0 (n+1))) := by
  have eq : R4Validity.enc (R5TriProbe.A 0 (n+1)) = tree ([[]] ++ [List.replicate n 0 ++ [0]]) := by
    rw [← List.replicate_succ',R5TriProbe.A,R4Validity.enc_node,tree]
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,col,R4Validity.col,
      List.map_replicate,entry,R4Validity.cell,R5TriProbe.pairs,List.replicate_zero]
    rw [R4Validity.enc_node,List.map_nil]; rfl
  rw [eq]
  exact ⟨by rw [snoc]; simp,n,expand _ (B:=[]) (s:=[]) (H:=[]) rfl rfl rfl n⟩

theorem jump_start {j i n : ℕ} (l : i < n) (a : j < n) : Jump (beginRows n) j (i+1) i := by
  have e : (beginRows n)[i+1]? = some (List.replicate n i) := by
    rw [beginRows,List.getElem?_append_right (by simp),List.length_singleton,Nat.add_sub_cancel,
      show i = i*1+0 by omega,copies_get (H:=[]) (L:=1) (k:=0) rfl l (by omega),block,List.getElem?_cons_zero]
    simp [bump]
  exact ⟨_,e,by simp [a]⟩

theorem route_start {j p i n : ℕ} (l : p < i) (h : i ≤ n) (a : j < n) :
    Trail (beginRows n) j i p := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|lt
    · exact .single (jump_start h a)
    · exact (ih lt (by omega)).head (jump_start h a)

theorem initial (n : ℕ) : Model (child (root 1) n) (beginRows n) := by
  let M := Dynamics.diagram (child (root 1) n).val
  have run : expandDiagram [1,0+3] n = .ok M := Dynamics.next_diagram_run (root 1).val n
  obtain ⟨dim,bd⟩ := seed_support 0 n run
  have size : M.size = n+1 := by
    have last : 1 < 0+3 := by omega
    obtain ⟨p⟩ := preparation_total [] _ (by simp) last
    rw [Except.ok.inj (run.symm.trans (p.expandDiagram_eq_spliceMountain_all last n)),
      p.spliceMountain_size]
    have r : p.root.column < 1 := p.root_before_last
    change 1+n*(1-p.root.column) = n+1
    rw [show p.root.column = 0 by omega,Nat.sub_zero,Nat.mul_one,Nat.add_comm]
  refine ⟨dim,R4Prefix.generated (R4Validity.generated_of_std (R5TriProbe.children 0 n).1)
    (.single (start n)),?_,?_⟩
  · rw [beginRows,List.length_append,copies_length (H:=[]) (L:=1) rfl,
      List.length_singleton,Nat.mul_one,Nat.add_comm]
    exact size.symm
  intro e
  have h : (Frame.ofMountain M).Normal := Dynamics.diagram_normal _
  have hi : e.lower.1.val < M.size := e.lower.1.isLt
  rw [size] at hi
  apply route_start (rawParent_column_lt h.toOrdered e.parent_eq) (Nat.le_of_lt_succ hi)
  have u := bd e.upper
  rw [e.row_eq h.rawRowGeometry,Nat.eq_zero_of_le_zero (e.degree_le h.rawRowGeometry (dim e.upper)),
    Row.coeff_bump_at] at u
  have := rawParent_column_lt h.toOrdered e.parent_eq
  unfold level band
  omega

noncomputable def labeling (z : R5WReselectReview.Cut) : Labeling (pred z.val) where
  label s x := ∃ X : Rows, tree X = R4Validity.enc x.val.val ∧ Model s X
  lower := by
    rintro s x ⟨X,hx,a⟩ ne i
    obtain ⟨Y,t,l⟩ := respond a ne i
    rw [hx] at l
    obtain ⟨y,gy,hy⟩ := R4Validity.path_of_std x.val.property l.to_reflTransGen
    have lt : y < x.val.val := (R4Validity.lt_iff _ _).mp
      (by rw [hy]; exact path_lt l (R4Validity.generated_of_std x.val.property))
    exact ⟨⟨⟨y,gy⟩,lt_trans lt x.property⟩,⟨Y,hy.symm,t⟩,lt⟩

theorem zero (n : ℕ) : rho (child (root 1) n) < R5TriProbe.R (R5TriProbe.child 0 n) := by
  let z := R5TriProbe.child 0 n
  letI := R5TriProbe.order z
  apply (labeling z).child_bound
  obtain ⟨y,gy,hy⟩ := R4Validity.path_of_std z.val.property (.single (start n))
  have lt : y < z.val.val := (R4Validity.lt_iff _ _).mp
    (by rw [hy]; exact path_lt (.single (start n)) (R4Validity.generated_of_std z.val.property))
  exact ⟨⟨⟨y,gy⟩,lt⟩,beginRows n,hy.symm,initial n⟩
end R5HighLow.Bare
