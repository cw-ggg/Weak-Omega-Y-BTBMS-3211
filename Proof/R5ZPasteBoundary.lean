import R5ZPasteSmall

/-! 量词界限。只检查双裸外形，甚至再查严格支撑，仍不能代替实际许可。 -/
set_option maxHeartbeats 1800000
namespace R5ZPaste
open R5WReselectReview (Cut)
open BTBMS BTBMS.Scan BTBMS.Closure R5ZFan R5ZSupportBT R5Z.Phys

def bad : Forest := .node [doubleRoot,[(1,.empty),(2,.empty)]]

theorem bad_shape : DoubleBlock bad ∧
    best bad = Tree.node [[],[(0,.empty),(1,.empty)]] := by decide +kernel

theorem self_parent {x : Cut} {i : ℕ} (k : x.val.val.cols[i]? = some [(i-1,.empty),(i,.empty)]) : False := by
  have g : (parents x.val.val (outer i))[1]? = some i := by
    rw [parents,outer,Tree.colAt,Tree.forestAt,Option.bind_some,k];rfl
  have l := parent_lt (std_inL x.val.property).1 g
  rw [outer_num] at l;exact lt_irrefl _ l

theorem bad_best : ¬ Native (best bad) := by
  rintro ⟨x,j⟩;apply self_parent (x:=x) (i:=1);rw [← j,bad_shape.2];rfl

theorem bad_adjoin {x : Cut} (s : Strong x.val.val) : ¬ Native (adjoin x.val.val bad) := by
  rintro ⟨y,e⟩
  have l := width_pos (R5Global.Ordinary.positive ((strong_raw _).mp s).1)
  apply self_parent (x:=y) (i:=x.val.val.cols.length+1)
  rw [← e,adjoin,Tree.cols,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  change some [(1+(x.val.val.cols.length-1),Tree.empty),(2+(x.val.val.cols.length-1),Tree.empty)] = _
  rw [Nat.add_sub_cancel,show 1+(x.val.val.cols.length-1) = x.val.val.cols.length by omega,show 2+(x.val.val.cols.length-1) = x.val.val.cols.length+1 by omega]

theorem bad_supply : ¬ Supplied bad := by
  intro v;obtain ⟨_,x,y,h⟩ := supplied_iff.mp v;exact bad_adjoin h.1 ⟨y,h.2.2.symm⟩

theorem bad_paste : ¬ Pasting bad := by
  intro j
  let a := R5TriProbe.node 0
  have k : a.val.val = R5TriProbe.L 0 := rfl
  have g : Strong a.val.val := by rw [k,← plain_iff];decide
  apply bad_adjoin g
  apply j a g
  · rw [k];have t : doubles (R5TriProbe.L 0) = [] := by decide
    rw [t];simp
  rw [k,bad_shape.2];decide +kernel

def hidden : Forest := .node [doubleRoot,[(1,.empty),(0,.empty),(1,.empty)]]

theorem hidden_data : DoubleBlock hidden ∧ best hidden = double rootBT ∧ support hidden = rootBT ∧
    strictSupport hidden = [] ∧ best hidden < adjoin rootBT hidden := by decide +kernel

theorem hidden_best : Native (best hidden) := by
  obtain ⟨a,e,_⟩ := finite_rank 0
  exact ⟨a,hidden_data.2.1.trans e⟩

theorem hidden_adjoin {x : Cut} (s : Strong x.val.val) : ¬ Native (adjoin x.val.val hidden) := by
  rintro ⟨y,e⟩
  let i := x.val.val.cols.length+1
  have l := width_pos (R5Global.Ordinary.positive ((strong_raw _).mp s).1)
  have g : y.val.val.colAt (outer i) = some [(i-1,.empty),(0,.empty),(i-1,.empty)] := by
    rw [outer,Tree.colAt,Tree.forestAt,Option.bind_some,← e,adjoin,Tree.cols,
      List.getElem?_append_right (by exact Nat.le_succ _)]
    simp only [i,Nat.add_sub_cancel_left,Nat.add_sub_cancel]
    change some [(1+(x.val.val.cols.length-1),Tree.empty),(0,.empty),(1+(x.val.val.cols.length-1),Tree.empty)] = _
    rw [show 1+(x.val.val.cols.length-1) = x.val.val.cols.length by omega]
  have t := std_inL y.val.property
  have u := parents_antitone_le t.1 t.2.2.2.1 g 1 1 (by simp)
  change i-1 ≤ 0 at u
  unfold i at u;omega

theorem hidden_supply : ¬ Supplied hidden := by
  intro v;obtain ⟨_,x,y,h⟩ := supplied_iff.mp v;exact hidden_adjoin h.1 ⟨y,h.2.2.symm⟩

theorem hidden_image : Desc [hidden] ∧ Word [hidden] ∧ Test [hidden] ∧ ¬ Image [hidden] := by
  refine ⟨by simp [Desc],by simpa [Word] using hidden_data.1,?_,fun h => hidden_supply (image_native.mp h).2.2.1⟩
  intro u d v e
  have g : d ∈ [hidden] := by rw [e];simp
  rw [List.mem_singleton.mp g,hidden_data.2.2.2.1];exact le_of_not_gt (List.not_lt_nil _)

theorem hidden_paste : ¬ Pasting hidden := by
  intro j
  obtain ⟨a,_,e,_⟩ := R5Series.Figure.Nest.Floor.one_exists 0
  have g := (strong_raw _).mpr ((strong a).mpr (.inl e))
  have r := unit.mpr e
  apply hidden_adjoin g
  apply j a g
  · rw [r];change ∀ t ∈ ([] : List Forest), hidden ≤ t;simp
  rw [r];exact hidden_data.2.2.2.2
end R5ZPaste
