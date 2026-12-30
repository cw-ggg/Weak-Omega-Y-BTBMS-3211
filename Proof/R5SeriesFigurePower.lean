import R5SeriesFigureVertical

/-! 可作任意层指数容器的同根双头。其普通下标就是弱侧的局部下标。 -/
set_option autoImplicit false
set_option maxHeartbeats 980000
namespace R5Series.Figure.Nest.Power
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child Ready)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
open scoped Ordinal
open Affine (num num_take)
variable {K j m n : ℕ} {x z : Cut} {p q : Data}

def root (K : ℕ) : Data := (Program.v K,R5TriProbe.L (K+1))
def row (K m : ℕ) : Data := (Program.w K m,Program.chain K m)

def join (j : ℕ) (p q : Data) : Data :=
  (mountY j p.1 q.1,.node (p.2.cols.take j ++ [(0,.empty)] :: (BTBMS.Scan.shift 0 j q.2).cols.tail))

theorem raw_row (K m : ℕ) : row K m = raw (wrow (K+1) m) (orow (K+1) m) := by
  exact Prod.ext (Program.w_val _ _).symm (Program.chain_val _ _).symm

theorem row_matched (K m : ℕ) : Matched K (row K m) := by
  rw [raw_row]
  refine ⟨_,_,rfl,wrow_start _ _,?_,wrow_attach _ _,?_,?_,Ord.M_ready _ _⟩
  · intro i l u
    rw [row_size] at u
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ u) with v|rfl
    · exact rep_links _ _ l v
    exact ((rep_peak (K+1) m).right_iff le_rfl).mp
      ((rep_down _ _ le_rfl).mpr ⟨rfl,rfl⟩) |>.1
  · rw [wrow_local,orow_rank]
  rw [orow_rank];exact level_fixed _ _

noncomputable section
abbrev low (K m : ℕ) := child (orow (K+1) m) 0

theorem end_col (K m : ℕ) : code (orow (K+1) m) = (code (low K m)).snoc R5PointAnchor.duo ∧
    Ready (code (low K m)).columns := by
  cases m with
  | zero => rw [low,orow,Ord.M_zero,J_zero];exact ⟨Ord.codeJ _,Ord.node_ready _⟩
  | succ m =>
    rw [low,orow,R5PointAnchor.double_zero (Ord.M_succ _ _) (Ord.M_ready _ _)]
    exact ⟨Ord.M_succ _ _,Ord.M_ready _ _⟩

theorem row_len (K m : ℕ) : (code (orow (K+1) m)).columns.length = 2+m+1 := by
  rw [orow,Ord.M_children,Ord.Jcols,List.length_append,List.length_replicate,List.length_cons,
    List.length_cons,List.length_cons,List.length_nil];omega

theorem low_len (K m : ℕ) : (code (low K m)).columns.length = 2+m := by
  have s := row_len K m
  rw [(end_col K m).1,TBMS.Native.Expr.columns,List.length_append,List.length_singleton] at s;omega

theorem ready (K m n : ℕ) : Ready (code (child (orow (K+1) m) n)).columns := by
  obtain ⟨e,f⟩ := end_col K m
  obtain ⟨_,_,s,h⟩ := f
  rw [R5PointAnchor.double_cols e s]
  exact (end_col K m).2.more (R5PointAnchor.clear_blocks h (R5PointAnchor.clear_bare (by decide)) _ _ _)

theorem lower (K m : ℕ) : next (row K (m+1)) 0 = row K m := by
  rw [raw_row,raw_row,raw_next]
  congr 1
  · apply Subtype.ext;apply Subtype.ext
    change (OmegaY.Expansion.Dynamics.next _ _).val = _
    rw [OmegaY.Expansion.Dynamics.next_zero,wrow_more,List.length_append,List.length_singleton,
      Nat.add_sub_cancel,List.take_left]
  exact R5PointAnchor.double_zero (Ord.M_succ _ _) (Ord.M_ready _ _)

theorem origin (K : ℕ) : next (row K 0) 0 = root K := by
  rw [raw_row,raw_next,orow,Ord.M_zero,J_zero]
  refine Prod.ext ?_ rfl
  change (OmegaY.Expansion.Dynamics.next _ 0).val = Program.v K
  rw [OmegaY.Expansion.Dynamics.next_zero,Program.w_val];rfl

theorem children (K m n : ℕ) : Local K (next (row K m) n) := by
  rw [raw_row,raw_next]
  refine ⟨_,_,rfl,?_,?_,?_,?_,ready K m n⟩
  · let v := wrow (K+1) m
    have w := row_size (K+1) m
    have h : OmegaY.Expansion.Dynamics.take (OmegaY.PTO.child v n).val 4 =
        OmegaY.Expansion.Dynamics.take v.val 4 := by
      apply code_injective
      rw [code_take,code_take];change (board _).take _ = (board _).take _
      rw [native v w (rep_peak _ _),term_cut _ _ (by omega)]
    have t := congrArg Subtype.val h
    change (OmegaY.PTO.child (wrow (K+1) m) n).val.val.take 4 = (wrow (K+1) m).val.val.take 4 at t
    rw [t,Program.w_val,Program.w,List.take_append_of_le_length (by exact le_rfl : 4 ≤ (Program.v K).length)]
    rfl
  · rw [native _ (row_size _ _) (rep_peak _ _)]
    exact links (rep_peak _ _) (by decide) ((rep_down _ _ le_rfl).mpr ⟨rfl,rfl⟩) (rep_links _ _) _
  · rw [native _ (row_size _ _) (rep_peak _ _)]
    exact (wrow_attach _ _).next _ le_rfl _
  rw [native _ (row_size _ _) (rep_peak _ _)];exact next_local K m n

theorem local_root (K : ℕ) : Local K (root K) := by rw [← origin];exact children _ _ _

theorem active (K m : ℕ) : Active (row K m) := by
  rw [raw_row]
  exact ⟨_,_,rfl,⟨_,_,_,_,(end_col _ _).1⟩,_,_,_,row_size _ _,rep_peak _ _,le_rfl⟩

theorem zero_row (K : ℕ) : seed K 0 = row K 0 := by
  rw [raw_row,wrow_zero,orow,Ord.M_zero]
  have z := good_seed K 0
  have h := (of_reach (Reach.start (K:=K) 0)).header
  rw [List.take_of_length_le (by rw [z.len,width_seed])] at h
  refine Prod.ext (h.trans (R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2)).symm) ?_
  rw [raw_seed,Ord.Vstart];rfl

theorem next_code (K m n : ℕ) :
    code (child (orow (K+1) m) (n+1)) =
    Socket.out (code (low K m)).columns 0 (code (child (orow (K+1) m) n)) := by
  obtain ⟨e,_,_,h,_⟩ := end_col K m
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [R5PointAnchor.double_cols e h,R5PointAnchor.recursion h,← R5PointAnchor.double_cols e h,
    Socket.out_cols,Socket.run,Socket.full (ready K m n)]

end
end R5Series.Figure.Nest.Power
