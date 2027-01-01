import R5ZThinOrder

/-! 反向许可只用 U < S ++ [4]，不预设新块的秩或相对性。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Thin
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open Letter (Relative)
variable {s t u v y : Expr}

theorem Head.no_three (v : Head s) : 3 ∉ s.val.tail := by
  rcases v with h|h
  · simp [h]
  obtain ⟨l,d⟩ := h.start
  rw [d,List.tail_cons,List.mem_cons]
  rintro (e|e)
  · contradiction
  obtain ⟨i,k,f⟩ := List.getElem_of_mem e
  have m : i < (s.val.drop 2).length := by rw [d];exact k
  have g : (s.val.drop 2)[i] = 3 := by simp only [d,List.drop_succ_cons,List.drop_zero];exact f
  rw [List.getElem_drop] at g
  rw [List.length_drop] at m
  have := h.high (by omega : 2 ≤ 2+i) (by unfold len;omega);omega

theorem between {x a b : List ℕ} (m : x ++ 3::a ≤ b) (k : b < x ++ [4]) :
    ∃ y, b = x ++ 3::y := by
  induction x generalizing b with
  | nil =>
    cases b with
    | nil => exact (m.not_gt List.Lex.nil).elim
    | cons b l =>
      rw [List.nil_append,List.cons_lt_cons_iff] at k
      rw [List.nil_append,← not_lt,List.cons_lt_cons_iff] at m
      have h := k.resolve_right (fun e => List.not_lt_nil _ e.2)
      have g := le_of_not_gt (fun v => m (.inl v))
      obtain rfl : b = 3 := by omega
      exact ⟨l,rfl⟩
  | cons c x ih =>
    cases b with
    | nil => exact (m.not_gt List.Lex.nil).elim
    | cons b l =>
      rw [List.cons_append,List.cons_lt_cons_iff] at k
      rw [List.cons_append,← not_lt,List.cons_lt_cons_iff] at m
      obtain rfl : b = c := by omega
      obtain ⟨y,rfl⟩ := ih (le_of_not_gt (fun z => m (.inr ⟨rfl,z⟩)))
        ((k.resolve_left (lt_irrefl _)).2)
      exact ⟨_,rfl⟩

theorem upper_four (z : Shape u) (w : t.val = join s u 1) : t.val < s.val ++ [4] := by
  rw [w,join,lex_left]
  rcases z with k|k
  · rw [k];exact List.Lex.nil
  obtain ⟨l,y⟩ := k.start
  rw [y];exact List.Lex.rel (by decide : 3 < 4)

theorem reverse_lt (v : Head s) (z : Shape u) (g : Relative u)
    (k : u.val < s.val ++ [4]) (w : t.val = join s u 1) : u.val < t.val := by
  have a := join_block v.block z w
  rcases z with m|m
  · obtain ⟨_,e⟩ := a.start;rw [m,e];simp
  obtain ⟨y,r,b,c,h,_⟩ := split_two m
  have l : y.val ≤ u.val := by
    rw [h,join,← not_lt];intro v
    have z := (lex_left y.val (r.val.tail.map (· + 0)) []).mp (by rw [List.append_nil];exact v)
    exact List.not_lt_nil _ z
  by_contra! bad
  have e : t.val ≤ y.val := by
    by_contra! o
    have p' : u.val < t.val := by
      obtain ⟨d,b'⟩ := b.start
      obtain ⟨f,a'⟩ := a.start
      simp [b',a'] at o
      have r' := bounded_append (d:=[]) o (a.inside a') (shape_cases c)
      rw [h];simpa [join,b',a'] using r'
    exact bad.not_gt p'
  have eq : ∃ q, y.val = s.val ++ 3::q := by
    obtain ⟨p,r⟩ := m.start
    rw [w,join,r] at e
    exact between (a:=p.map (·+1)) e (l.trans_lt k)
  obtain ⟨q,d⟩ := eq
  obtain ⟨x,r',p,_,x',z',h',_,_⟩ := split_three b
  have a' : x = s := by
    have z : ∀ i ∈ s.val.tail, (i != 3) = true := by
      intro i k
      have : i ≠ 3 := by intro e;subst i;exact v.no_three k
      simp [this]
    obtain ⟨l,y0⟩ := v.block.start
    rw [y0,List.tail_cons] at z
    apply Subtype.ext
    rw [p,d,y0,List.cons_append,List.tail_cons,List.takeWhile_append_of_pos z]
    simp
  subst x
  have g' := local_before h g
  have r0 := ((block_relative v z' h').mp g').2.2.trans_le l
  have y0 : y.val < t.val := by
    rw [h',w,join,join,lex_left,lex_shift]
    obtain ⟨i,c⟩ := z'.start
    obtain ⟨j,b⟩ := m.start
    rw [c,b] at r0 ⊢;simpa using r0
  exact e.not_gt y0

theorem reverse_relative (v : Head s) (z : Shape u) (p : Relative s) (g : Relative u)
    (k : u.val < s.val ++ [4]) (w : t.val = join s u 1) : Relative t :=
  (block_relative v z w).mpr ⟨p,g,reverse_lt v z g k w⟩
end R5Z.Thin
