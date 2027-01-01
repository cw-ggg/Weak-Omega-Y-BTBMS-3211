import R5ZRenameBTShape

/-! 自然数下标的实际叶逐项满足严格 (3.1)，不要求新字母已供应。 -/
set_option maxHeartbeats 1800000
namespace R5ZRenameBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun


def least : Forest := .node [doubleRoot]

theorem finite_scan (n : ℕ) : scanLetters (R5ZFan.finite n) = List.replicate (n+1) least := by
  have aux (x : Forest) (i k : ℕ) (hi : 0 < i) (t : x.cols.drop i = List.replicate k doubleRoot) :
      (sites i (x.cols.drop i)).map (scanAt x) = List.replicate k least := by
    induction k generalizing i with
    | zero => rw [t];rfl
    | succ k ih =>
      rw [List.replicate_succ] at t
      have e : x.cols.drop (i+1) = List.replicate k doubleRoot := by rw [← List.drop_drop,t];rfl
      have l := ih (i+1) (by omega) e
      rw [e] at l
      have z : scanAt x i = least := by
        have u : segment 1 (List.replicate k doubleRoot) = [] := by cases k <;> rfl
        rw [scanAt,trim,tailAt,Tree.cols,t,List.tail_cons,u]
        simp [least,Tree.map,Tree.mapCols,Tree.mapCol,down,show ¬ i ≤ 0 by omega,doubleRoot,lowRoot,Tree.empty]
      rw [t,sites_cons,if_neg (by decide),List.map_cons,z,l,List.replicate_succ]
  have k : R5ZFan.cut (R5ZFan.finite n) = 1 := by rw [R5ZFan.cut,R5ZFan.finite,Tree.cols,List.replicate_succ];rfl
  rw [scanLetters,k,if_neg (by decide),scanBlocks,← List.drop_one,aux _ 1 (n+1) (by decide) rfl]
  exact List.filter_eq_self.mpr fun x m => by obtain rfl := (List.mem_replicate.mp m).2;rfl

def FiniteLeaves (d : Forest) := ∀ a ∈ atoms d, ∃ i, a = R5ZFan.finite i

variable {d a : Forest} {w : List Forest}

theorem above_least (l : DoubleBlock d) (m : a ∈ atoms d) : least < d := by
  obtain ⟨cs,e⟩ := l.start
  have b : d = .node (doubleRoot::cs) := by rw [← e,R5ZPaste.node_cols]
  rw [b] at m ⊢
  cases cs with
  | nil => exact (List.not_mem_nil m).elim
  | cons => exact (board_lt _ _).mpr (List.Lex.cons List.Lex.nil)

theorem automatic (o : Desc (d::w)) (p : ∀ b ∈ d::w, DoubleBlock b)
    (s : ∀ b ∈ d::w, FiniteLeaves b) : TableTest (d::w) := by
  intro b m x k
  have h : b ≤ d := by
    rcases List.mem_cons.mp m with rfl|e
    · exact le_rfl
    exact (List.pairwise_cons.mp o).1 _ e
  obtain ⟨i,rfl⟩ := s _ m _ k
  rw [finite_scan,List.replicate_succ]
  exact List.Lex.rel ((above_least (p _ m) k).trans_le h)

theorem single (p : DoubleBlock d) (s : FiniteLeaves d) : TableTest [d] :=
  automatic (by simp [Desc]) (by simpa) (by simpa)

theorem permitted (p : DoubleBlock d) (s : FiniteLeaves d) : Image [d] ↔ Supplied d := by
  rw [R5ZBTFirst.ordinary_image,and_iff_left (single p s)]
  simp [Desc]

end R5ZRenameBT
