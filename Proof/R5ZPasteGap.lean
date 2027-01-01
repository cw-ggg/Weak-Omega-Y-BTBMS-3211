import R5ZPasteBoundary

/-! 实际拼接失效若发生，能在原起点之上的同一列前缀内定位单次展开越界。 -/
set_option maxHeartbeats 1800000
namespace R5ZPaste
open R5WReselectReview (Cut)
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT
open R5PointAnchor (code child)
variable {x y a : Cut} {d t F : Forest} {ws : List Forest}

def Miss (F : Forest) (y : Cut) := F < y.val.val ∧ (step y (mu F + 1)).val.val < F

theorem miss_iff (l : F ≤ x.val.val) : ¬ Native F ↔ ∃ y : Cut, y.val.val ≤ x.val.val ∧ Miss F y := by
  constructor
  · intro n
    induction x using R5WEqualityWindow.orderF.wf.induction with
    | h x ih =>
      have k := l.lt_of_ne fun h => n ⟨x,h⟩
      rcases lt_or_ge (step x (mu F + 1)).val.val F with b|b
      · exact ⟨x,le_rfl,k,b⟩
      obtain ⟨y,v,w⟩ := ih _ (step_lt k _) b
      exact ⟨y,v.trans (step_lt k _).le,w⟩
  rintro ⟨y,_,l',t⟩ ⟨z,rfl⟩
  obtain ⟨_,e,v,_⟩ := R4Forest.uniform z.val.property (std_inL y.val.property) l' le_rfl
  rw [R5PointAnchor.expand] at e
  rw [step_eq,Option.some.inj e] at t;exact t.not_ge v

theorem best_miss (h : Admission x y d) : ¬ Native (best d) ↔
    ∃ z : Cut, z.val.val ≤ y.val.val ∧ Miss (best d) z := miss_iff (best_admitted h)

theorem cover_at (p : DoubleBlock d) (s : Strong x.val.val) (l : ∀ b ∈ doubles x.val.val, d ≤ b)
    (k : best d < adjoin x.val.val d) : ∃ z : Cut, x.val.val.cols <+: z.val.val.cols ∧ adjoin x.val.val d ≤ z.val.val := by
  by_cases n : doubles x.val.val = []
  · have u : doubleRoot ∉ x.val.val.cols := by
      have e := rebuild s
      rw [n] at e
      change Tree.node ((high x.val.val).cols ++ []) = _ at e
      rw [List.append_nil,node_cols] at e
      rw [← e];exact (R5ZFan.cut_spec x.val.val).1
    obtain ⟨y,h,v⟩ := high_cover s u p ((best_primary p).trans k.le)
    -- 对此处的上界保留三裸的生成地址。
    have f (m : ℕ) : x.val.val.cols <+: (child y m).val.val.cols := by
      obtain ⟨cs,g,_⟩ := clean_cols ((strong_raw _).mp s).1
      rw [grows s h]
      cases m with
      | zero => rw [g];exact List.prefix_refl _
      | succ m => rw [Function.iterate_succ_apply',grow,g,List.tail_cons];exact ⟨_,List.cons_append⟩
    exact ⟨_,f _,v⟩
  obtain ⟨ws,t,e⟩ := last_form n
  have m : t ∈ doubles x.val.val := by rw [e];simp
  have w : ∃ vs, letters x.val.val = vs ++ [t] := by
    rw [letters,e];split
    · cases ws with
      | nil => rw [List.nil_append,prepend];split;exact ⟨[_],rfl⟩;exact ⟨[],rfl⟩
      | cons a ws => rw [List.cons_append,prepend];split;exact ⟨_::a::ws,rfl⟩;exact ⟨a::ws,rfl⟩
    exact ⟨_,rfl⟩
  obtain ⟨vs,b⟩ := w
  have q : x.val.val ≠ rootBT := by intro r;rw [r] at n;exact n rfl
  obtain ⟨a,z,o,g⟩ := last_again (show Image (vs ++ [t]) from ⟨x,⟨s,q⟩,by
    rw [scan_letters ((strong_raw _).mp s).1,b]⟩)
  obtain rfl := letters_inj s g.1 (b.trans o.symm)
  exact ⟨z,by rw [g.2.2];exact List.prefix_append _ _,((adjoin_le _).mpr (l _ m)).trans_eq g.2.2.symm⟩

theorem paste_miss (p : DoubleBlock d) (s : Strong x.val.val) (l : ∀ b ∈ doubles x.val.val, d ≤ b)
    (k : best d < adjoin x.val.val d) : ¬ Native (adjoin x.val.val d) ↔
    ∃ y : Cut, x.val.val.cols <+: y.val.val.cols ∧ Miss (adjoin x.val.val d) y := by
  obtain ⟨z,u,t⟩ := cover_at p s l k
  constructor
  · intro n
    obtain ⟨y,w,g⟩ := (miss_iff t).mp n
    refine ⟨y,?_,g⟩
    have v := (prefix_le (F:=x.val.val) (G:=adjoin x.val.val d) (List.prefix_append _ _)).trans_lt g.1
    rcases w.eq_or_lt with e|e
    · rw [e];exact u
    obtain ⟨vs,f⟩ := u
    rw [← node_cols z.val.val,← node_cols y.val.val,← f,board_lt] at e
    rw [← node_cols x.val.val,← node_cols y.val.val,board_lt] at v
    obtain ⟨ds,o,_⟩ := board_interval v.le e
    exact ⟨ds,o.symm⟩
  rintro ⟨y,_,g⟩;exact (miss_iff g.1.le).mpr ⟨y,le_rfl,g⟩
end R5ZPaste
