import R5ZFeeForestTree
/-! 同一旧号表的实际试写。前缀中两表用同一嵌入，落点之后的真新号直接用目标坐标。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {u v m f q d r n i j x y k w z : ℕ} {g h : Addr} {a b : Side}

def original : Atlas := ⟨fun _ => id,fun _ => strictMono_id⟩
def left (q d : ℕ) : Atlas := ⟨fun _ => push q d,fun _ => pushMono q d⟩
def right (q d : ℕ) : Atlas where
  name k := if k < q+d then push q d else id
  strict k := by split;exact pushMono q d;exact strictMono_id

theorem common_rows (w : A.Same B x) (l : v ≤ x) (i : ℕ) : rows B i v = rows A i v := by
  apply List.map_congr_left
  intro j h
  have := List.mem_range'_1.mp h
  exact (records_before w (by omega)).symm

theorem prefix_block (w : A.Same B x) (o : A.Ordered) (t : B.Ordered) (b : x < B.n)
    (e : records B x ≤ records A x) (p : RootRange A (records A i) i j) (l : j ≤ x) :
    endpoint B i = j := by
  have y : records B j ≤ records A j := l.lt_or_eq.elim
    (fun h => (records_before w h).symm.le) (fun h => h.symm ▸ e)
  have z := p.prefix (w.restrict l) t (l.trans_lt b) le_rfl
    (y.trans (rows_exit o p (rows_cons (Nat.lt_succ_self _))))
  exact end_at (by rw [← z.starts] at z;exact z)

theorem Stem.common (p : Stem A u i j k) (w : A.Same B (q+d)) (o : A.Ordered) (t : B.Ordered)
    (b : q+d < B.n) (e : records B (q+d) ≤ records A (q+d)) (l : j ≤ q+d) :
    (right q d).read B i = (left q d).read A i := by
  obtain ⟨_,_,y⟩ := p.pair
  have r := p.block.nonempty.trans_le l
  have z := p.before.trans (p.direct.1.left.trans r)
  have same : (right q d).name k = (left q d).name k := by simp only [right,left,if_pos z]
  rw [p.read,Atlas.read,← records_before w r,y,prefix_block w o t b e p.block l]
  simp only [entry,ofLex_toLex,Atlas.tree,Atlas.coding,same,common_rows w l]
  have f : (right q d).extend k = (left q d).extend k := by funext i;rw [Atlas.extend,Atlas.extend,same]
  rw [f]

theorem trial_common (w : Window A B q d g) (o : A.Ordered) (s : Anchors A) (c : Returns A)
    (ex : Inactive A) (e : records B (q+d) ≤ records A (q+d)) :
    Common A ((left q d).parts A) ((right q d).parts B) (q+d) := by
  intro m u v h l i r b
  have p := c.marked s o ex h
  cases t : absName A m v i with
  | none =>
    change weak B u i v = weak A u i v
    rw [weak,weak,common_rows w.same l]
  | some n =>
    obtain ⟨j,a,k⟩ := find_root o p.block r.1.left b
    have f := (p.stem r k a t).common w.same o w.ord (Table.bound w.top.bit) e (a.trans l)
    exact ⟨congrArg (fun t => (ofLex t).1) f,congrArg (fun t => (ofLex t).2) f⟩
end
end R5Z.Fee.Pieces.Forest
