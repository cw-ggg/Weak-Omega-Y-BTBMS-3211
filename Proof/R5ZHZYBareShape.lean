import R5ZHZYBareWindow
/-! 窗口内的共同前缀和第一处可变的附高。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZHZYBare
open BTBMS R5Z.Phys
noncomputable section

theorem head_le {α : Type} [LinearOrder α] {a b : α} {x y : List α} (h : a::x ≤ b::y) :
    a < b ∨ a = b ∧ x ≤ y := by
  rcases h.lt_or_eq with l|e
  · exact (List.cons_lt_cons_iff.mp l).imp_right fun t => ⟨t.1,t.2.le⟩
  exact .inr ⟨(List.cons.inj e).1,(List.cons.inj e).2.le⟩

theorem same_prefix {p x y z : List Column}
    (l : board (p ++ x) ≤ board z) (r : board z < board (p ++ y)) :
    ∃ u, z = p ++ u ∧ board x ≤ board u ∧ board u < board y := by
  induction p generalizing z with
  | nil => exact ⟨z,rfl,l,r⟩
  | cons a p ih =>
    cases z with
    | nil => exact (l.not_gt (List.nil_lt_cons ..)).elim
    | cons b z =>
      change tokens a :: board (p ++ x) ≤ tokens b :: board z at l
      change tokens b :: board z < tokens a :: board (p ++ y) at r
      rcases head_le l with t|⟨t,w⟩
      · rcases List.cons_lt_cons_iff.mp r with h|h
        · exact (t.not_gt h).elim
        exact (t.ne h.1.symm).elim
      obtain rfl := tokens_inj t
      obtain ⟨u,rfl,lo,hi⟩ := ih w (List.cons_lt_cons_self.mp r)
      exact ⟨u,rfl,lo,hi⟩

theorem column_bounds {n : ℕ} {C : Column}
    (l : tokens [(n,stack n 0 1),(n,.empty)] ≤ tokens C)
    (h : tokens C < tokens [(n,stack n 0 2)]) :
    ∃ H c, C = (n,H)::c ∧ stack n 0 1 ≤ H ∧ H < stack n 0 2 := by
  cases C with
  | nil => exact (l.not_gt (List.nil_lt_cons ..)).elim
  | cons a c =>
    obtain ⟨p,H⟩ := a
    have v := (List.cons_lt_cons_iff.mp h).resolve_right fun t => List.not_lt_nil _ t.2
    rw [Prod.Lex.lt_iff] at v
    have w := head_le l
    have u : toLex (n,stack n 0 1) ≤ toLex (p,H) := w.elim le_of_lt fun e => e.1.le
    rw [←not_lt,Prod.Lex.lt_iff] at u
    rcases v with e|⟨e,h⟩
    · exact (u (.inl e)).elim
    change p = n at e
    subst p
    exact ⟨H,c,rfl,le_of_not_gt fun a => u (.inr ⟨rfl,a⟩),h⟩

theorem band_shape {n : ℕ} (x : Band n) : ∃ H c cs,
    x.val.val.val.cols = (R5ZFullPairRank.array 0 0 n).cols ++ ((n,H)::c)::cs ∧
    stack n 0 1 ≤ H ∧ H < stack n 0 2 := by
  have l : middle n ≤ x.val.val.val := x.property.1
  have h : x.val.val.val < tower n 2 := x.property.2
  have eq : Tree.node x.val.val.val.cols = x.val.val.val := by cases x.val.val.val;rfl
  rw [←eq] at l
  have lo0 := (board_le ((R5ZFullPairRank.array 0 0 n).cols ++ [[(n,stack n 0 1),(n,.empty)]]) x.val.val.val.cols).mp l
  rw [←eq] at h
  have hi0 := (board_lt x.val.val.val.cols ((R5ZFullPairRank.array 0 0 n).cols ++ [[(n,stack n 0 2)]])).mp h
  obtain ⟨(_|⟨C,cs⟩),e,lo,hi⟩ := same_prefix lo0 hi0
  · exact (lo.not_gt (List.nil_lt_cons ..)).elim
  have m := (head_le lo).elim le_of_lt (fun t => t.1.le)
  have v := (List.cons_lt_cons_iff.mp hi).resolve_right fun t => List.not_lt_nil _ t.2
  obtain ⟨H,c,rfl,w⟩ := column_bounds m v
  exact ⟨H,c,cs,e,w⟩
end
end R5ZHZYBare
