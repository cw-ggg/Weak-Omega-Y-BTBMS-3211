import CopyLinks
import OneY.PairPTO.NativeRound
/-! 从原生复制的每条新父边反取一条旧父边。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZHZYMountain
open OneY OneY.Numeric OneY.RootGeometry OneY.RootIndexed OneY.Normalization

def move (c x b v : Nat) := if v < c then v else v + b*(x-c)

theorem move_zero (c x v : Nat) : move c x 0 v = v := by simp [move]

theorem move_strict {c x b u v : Nat} (h : u < v) : move c x b u < move c x b v := by
  unfold move
  split <;> split <;> omega

theorem move_seam {c x : Nat} (h : c < x) (b : Nat) : move c x b x = move c x (b+1) c := by
  simp only [move,if_neg (Nat.not_lt_of_ge (Nat.le_of_lt h)),if_neg (Nat.lt_irrefl _)]
  exact (PairPTO.Native.Blocks.succ_cut h b).symm

variable {A : RootedRow} {K d x c b n i r v p j : Nat}

/-- 不发生提升的层还须保留实际行号。 -/
theorem interior (h : BadAt A K d x c) (cv : c < v) (vx : v < x)
    (hr : r < (expandedMountain A h i).height ((badCoordinates A h).encode v b)) :
    ∃ u, (K ≤ i → u = r) ∧ u < (originalMountain A i).height v ∧
      CopiedFrom (badCoordinates A h) b (rowAtom i (originalMountain A i) u v)
        (rowAtom i (expandedMountain A h i) r ((badCoordinates A h).encode v b)) := by
  rcases Nat.lt_trichotomy i K with lo|eq|hi
  · obtain ⟨u,e⟩ := expanded_nonroot_source A h i b r v cv vx hr
    exact ⟨u,by omega,e⟩
  · subst i
    refine ⟨r,fun _ => rfl,?_⟩
    let T := badAtTerminalContext A h
    have e : expandedMountain A h K = T.toRowMountain := by
      simp only [expandedMountain,Nat.lt_irrefl,↓reduceDIte,↓reduceIte]
      rfl
    rw [e] at hr ⊢
    exact terminal_rowAtom_source T K b r v (Nat.le_of_lt cv) vx (.inl cv) hr
  refine ⟨r,fun _ => rfl,?_⟩
  let T : OrdinaryCopy.Context := ⟨originalMountain A i,badCoordinates A h⟩
  have e : expandedMountain A h i = T.toRowMountain := by
    simp only [expandedMountain,Nat.not_lt_of_ge (Nat.le_of_lt hi),Ne.symm (Nat.ne_of_lt hi),↓reduceDIte,↓reduceIte]
    rfl
  rw [e] at hr ⊢
  exact ordinary_rowAtom_source T i b r v (Nat.le_of_lt cv) vx hr

theorem copied (h : BadAt A K d x c) (hj : x ≤ j)
    (w : j < (badCoordinates A h).width n) (hr : r < (expandedMountain A h i).height j) :
    ∃ v b u, (v < x ∧ b ≤ n ∨ v = x ∧ b < n ∧ (i < K ∨ i = K ∧ u < d)) ∧
      (K ≤ i → u = r) ∧ u < (originalMountain A i).height v ∧
      CopiedFrom (badCoordinates A h) b (rowAtom i (originalMountain A i) u v)
        (rowAtom i (expandedMountain A h i) r j) := by
  let C := badCoordinates A h
  have lt : C.y < j := Nat.lt_of_lt_of_le C.root_lt_last hj
  obtain ⟨cv,vx⟩ := C.source_bounds j
  generalize ev : C.source j = v at cv vx
  generalize eb : C.block j = b
  have e : C.encode v b = j := by rw [← ev,← eb]; exact C.encode_coordinates lt
  clear ev eb
  have bn : b ≤ n := by
    apply Nat.le_of_not_gt
    intro l
    have le := Nat.mul_le_mul_right C.length (show n+1 ≤ b from l)
    rw [Nat.succ_mul] at le
    have := C.root_add_length
    change j < C.x + n*C.length at w
    change v + b*C.length = j at e
    omega
  rw [← e] at hr ⊢
  rcases Nat.eq_or_lt_of_le vx with he|l
  · change v = x at he
    subst v
    have bt : b < n := by
      refine Nat.lt_of_le_of_ne bn ?_
      intro a
      subst b
      exact Nat.not_lt_of_ge (Nat.le_of_eq e) w
    by_cases lo : i < K
    · let L := badAtLowerContext A h lo
      have eq : expandedMountain A h i = L.toRowMountain := by
        simp only [expandedMountain,lo,↓reduceDIte,L]
      rw [eq] at hr ⊢
      obtain ⟨u,hu,g⟩ := lower_rowAtom_source L i b r x cv (Nat.le_refl _) hr
      exact ⟨x,b,u,.inr ⟨rfl,bt,.inl lo⟩,by omega,hu,g⟩
    by_cases low : i = K ∧ r < d
    · obtain ⟨rfl,rd⟩ := low
      let T := badAtTerminalContext A h
      have eq : expandedMountain A h i = T.toRowMountain := by
        simp only [expandedMountain,Nat.lt_irrefl,↓reduceDIte,↓reduceIte]
        rfl
      rw [eq]
      exact ⟨x,b,r,.inr ⟨rfl,bt,.inr ⟨rfl,rd⟩⟩,fun _ => rfl,terminal_low_rowAtom_source T i b r rd⟩
    have ex : C.encode x b = C.encode c (b+1) := (blockCut_succ C b).symm
    rw [ex] at hr ⊢
    exact ⟨c,b+1,r,.inl ⟨C.root_lt_last,bt⟩,fun _ => rfl,
      expanded_root_source A h i (b+1) r (by omega) (fun t => by omega) hr⟩
  obtain ⟨u,a⟩ := interior h cv l hr
  exact ⟨v,b,u,.inl ⟨l,bn⟩,a⟩

end R5ZHZYMountain
