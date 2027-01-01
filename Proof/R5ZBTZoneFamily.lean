import R5ZBTZoneDirect

/-! 任意原生 ε 点的一次单裸挂接。直接核定实际最大材料、唯一弱区、全部叶和严格支撑。 -/
set_option maxHeartbeats 1600000
namespace R5ZBTZone
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT
open R5WReselectReview (Cut)
open R5Z.Cantor (B Normal Form b_score leaves)
open R5Z.Cantor.BT (cnf read)
open R5Global.Ordinary (Clean)
variable {x e : Cut} {d : Forest}

theorem direct_occurs (h : leaf x.val.val) : Occurs (direct x.val.val) e ↔ e = x := by
  have c := ((strong_raw _).mp h.1).1
  have k : (cnf x.val.val).term = Form.atom x.val.val := by
    apply Normal.unique B.identify (read x).1
    · exact Normal.leaf (by rw [b_score];exact (leaf_iff _).mp h)
    exact (read x).2.trans (b_score x).symm
  rw [Occurs,mem_atoms,direct_name c]
  simp only [List.mem_singleton,exists_eq_left,k]
  exact (List.mem_singleton (a:=e.val.val) (b:=x.val.val)).trans raw_injective.eq_iff

theorem gap_start (c : Clean x) : Gap x.val.val ∧ Start x.val.val := by
  refine ⟨fun i h => ?_,head_empty c,?_⟩
  · rw [← h.restore,mapped_shift h.pos]
  obtain ⟨cs,g,_⟩ := clean_cols c
  rw [g,List.tail_cons]
  cases cs with
  | nil => rfl
  | cons a cs =>
    obtain ⟨_,_,rfl⟩ := root_first c g;rfl

theorem strong_floor (p : DoubleBlock d) (s : Strong x.val.val) :
    ∃ a : Cut, floorAt d x.val.val = a.val.val ∧ Strong a.val.val ∧ a.val.val ≤ x.val.val ∧
      x.val.val < adjoin a.val.val d := by
  obtain ⟨g,u⟩ := gap_start ((strong_raw _).mp s).1
  obtain ⟨⟨t,b⟩,_,_⟩ := R5ZSupportBT.cut_spec p g u
  obtain ⟨a,r,h,k⟩ := strong_prefix s b.symm (by simp [floorAt,Tree.cols])
  have j : floorAt d x.val.val = a.val.val := by rw [r];cases floorAt d x.val.val;rfl
  exact ⟨a,j,h,le_of_not_gt (fun l => k.not_gt ((R5TriProbe.compare _ _).mpr l)),
    by rw [← j];exact cut_sufficient p g u⟩

theorem direct_strict (h : leaf x.val.val) :
    strictSupport (direct x.val.val) = above (direct x.val.val) (letters x.val.val) := by
  have c := ((strong_raw _).mp h.1).1
  obtain ⟨a,g,s,l,u⟩ := strong_floor (direct_double c) h.1
  rw [strictSupport,support,direct_best h,g]
  exact (interval (direct_double c) s h.1 l u).symm

theorem direct_formula (h : leaf x.val.val) : LeafFormula Occurs (direct x.val.val) := by
  have k := direct_strict h
  refine ⟨?_,.inr ⟨x,(direct_occurs h).mpr rfl,k⟩⟩
  intro e m
  obtain rfl := (direct_occurs h).mp m
  exact ⟨h,(absent (direct_double ((strong_raw _).mp h.1).1).1 m).1,k.ge⟩

theorem direct_nonempty (h : leaf x.val.val) (u : doubleRoot ∉ x.val.val.cols) :
    strictSupport (direct x.val.val) = [lift x.val.val] := by
  have c := ((strong_raw _).mp h.1).1
  have t : 1 < x.val.val.cols.length := by
    rw [← List.idxOf_eq_length_iff.mpr u];exact (high_trivial h.1).mp (by rw [high_self u];exact h.2)
  have l : direct x.val.val < lift x.val.val := by
    let y := Tree.node x.val.val.cols.tail
    let w := Tree.node (lowRoot :: (shift 0 1 y).cols)
    have l : w < y := by
      unfold w y
      rw [board_lt]
      obtain ⟨cs,g,n⟩ := clean_cols c
      cases cs with
      | nil => exact (h.2 (by rw [← root_tail (head_empty c),g];rfl)).elim
      | cons a cs =>
        rw [g,List.tail_cons];apply List.Lex.rel
        by_contra! f
        have small : tokens lowRoot < tokens doubleRoot := List.Lex.cons List.Lex.nil
        rcases shortest (f.trans small.le) with rfl|rfl|rfl
        · exact n (.head _)
        · exact h.1.2 (by rw [g];simp)
        exact small.not_ge f
    have z := earlier l
    rw [← shift_succ] at z
    have q : shift 0 1 w = Tree.node (bare 1 :: (body x.val.val).cols) := by
      have i (F : Forest) : Tree.node F.cols = F := by cases F;rfl
      change Tree.node (bare 1 :: (shift 0 1 (.node (shift 0 1 y).cols)).cols) = _
      rw [i,show shift 0 1 (shift 0 1 y) = shift 0 2 y from
        R5Z.BT.gap_comp (x:=0) (u:=0) (z:=1) 1 le_rfl (by decide) _]
      rfl
    rw [q] at z
    have i (F : Forest) : Tree.node F.cols = F := by cases F;rfl
    conv_rhs at z => rw [← i (capBT y)]
    rw [direct,lift,board_lt];exact List.Lex.cons ((board_lt _ _).mp z)
  rw [direct_strict h,high_letters h.1 u,if_pos t,above,List.takeWhile_cons,if_pos (decide_eq_true l)];rfl
end R5ZBTZone
