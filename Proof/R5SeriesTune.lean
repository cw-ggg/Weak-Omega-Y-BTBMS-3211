import R5SeriesProfile

/-! 不等宽公开列的对齐。只改变末列，每次对齐都保持已指定的祖先边。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Series.Rows
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open Grid (H GH)
noncomputable section
variable {A B : Table} {e r x n a i j k d m o b t : ℕ} {h g : Addr} {f l : ℕ → ℕ}
  {u v : Family} {δ : Bool}

theorem Mark.pop (q : Mark δ A a n f m u) (p : A.Peak x G a) : Mark δ p.down x n f m u := by
  refine ⟨?_,q.double,q.width,fun b c => (p.left_iff (lt (q.reaches b c))).mpr (q.reaches b c),?_⟩
  · refine ⟨q.lines.two,q.lines.zero,q.lines.one,q.lines.sorted,fun y =>
      (p.left_iff (lt (q.lines.active y))).mpr (q.lines.active y),?_⟩
    intro h i v
    rcases lt_or_ge i a with s|s
    · exact q.lines.cover ((p.left_iff s).mp v)
    obtain ⟨v',k⟩ := (p.right_iff s).mp v
    exact (k.not_ge (minG v')).elim
  intro eq i k s l v
  rcases lt_or_ge k a with r|r
  · exact q.nearest eq s l ((p.left_iff r).mp v)
  obtain ⟨v',k⟩ := (p.right_iff r).mp v
  exact (k.not_ge (minG v')).elim

theorem wt_down (w : A.n = x+1) (p : A.Peak x h a) (s : 2 ≤ a) : wt 2 p.down < wt 2 A := by
  have l : x+1 ≤ (term p 1).n := by rw [term_n,border,one_mul];have := p.left;omega
  have eq : (term p 1).take (x+1) = p.down := take_eq
    (((take_same _ _).restrict (l.trans_eq (term_n p 1))).trans (tiles p 1).start) l rfl
  rw [← eq]
  rcases l.eq_or_lt with same|lt
  · rw [take_long same.ge]; exact lt_wt (term_step p w s 1)
  exact (wt_take (s.trans p.left.le |>.trans (Nat.le_succ _)) lt).trans (lt_wt (term_step p w s 1))

theorem tune (w : A.n = x+1) (c : Cross A 2 1) (y : 2 ≤ a) (q : A h a x) :
    ∃ B, B.n = x+1 ∧ Cross B 2 1 ∧ B.take x = A.take x ∧ wt 2 B ≤ wt 2 A ∧ B.Peak x h a ∧
      ∀ {g i}, g ≤ h → (g = h → i ≤ a) → (B g i x ↔ A g i x) := by
  induction A using Table.wellFounded.transGen.induction with
  | h A ih =>
    obtain ⟨u,b,p⟩ := (split_last A x).resolve_left fun v => v q
    by_cases done : h = u ∧ a = b
    · obtain ⟨rfl,rfl⟩ := done
      exact ⟨A,w,c,rfl,le_rfl,p,fun _ _ => Iff.rfl⟩
    have l := c.active p y q
    have e {g i} (z : g ≤ h) (v : g = h → i ≤ a) : p.down g i x ↔ A g i x := by
      rcases (z.trans (p.high q).1).eq_or_lt with rfl|s
      · have u0 := z.antisymm (p.high q).1
        have k := (p.high q).2 u0.symm
        have b : i < b := (v u0).trans_lt (k.lt_of_ne fun f => done ⟨u0.symm,f⟩)
        rw [p.left_iff b,branch p.bit b le_rfl]
      exact p.lower_iff s
    obtain ⟨B,s,b0,b1,t,f,h'⟩ := ih _ (p.desc w) p.down_n (c.down p l)
      ((e le_rfl (fun _ => le_rfl)).mpr q)
    refine ⟨B,s,b0,b1.trans ?_,t.trans (wt_down w p l).le,f,fun a b => (h' a b).trans (e a b)⟩
    apply Table.ext
    · rw [take_n,take_n,p.down_n,w]
    intro g i j h
    rw [take_bit,take_bit,p.down_same (lt_min_iff.mp h).1]

theorem Mark.tune (s : Mark false A x n f (j+1) u) (w : A.n = x+1) (c : Cross A 2 1) :
    ∃ B, B.n = x+1 ∧ Cross B 2 1 ∧ B.take x = A.take x ∧ wt 2 B ≤ wt 2 A ∧
      B.Peak x (Row (f j)) (u j).1 ∧ Mark false B x (j+1) f (j+1) u := by
  have l : j < n := s.width
  have p := s.reaches l (Nat.lt_succ_self _)
  have y := s.double
  have m : 2 ≤ (u j).1 := (s.lines.one ▸ s.lines.mono (show 1 ≤ j by omega) l : 2 ≤ f j).trans
    (show f j ≤ (u j).1 from Table.le p)
  obtain ⟨B,w',c',e,d,r,b⟩ := Rows.tune w c m p
  have h {i} (u0 : i < j+1) : B (Row (f i)) (u i).1 x := by
    rcases (Nat.le_of_lt_succ u0).eq_or_lt with rfl|z
    · exact r.bit
    exact (b (inc (s.lines.sorted z l)).le (fun h => ((inc (s.lines.sorted z l)).ne h).elim)).mpr
      (s.reaches (by omega) u0)
  refine ⟨B,w',c',e,d,r,⟨y,s.lines.zero,s.lines.one,fun t l' => s.lines.sorted t (by omega),
    fun u => root (h u),?_⟩,y,show j+1 ≤ j+1 from le_rfl,fun _ l => h l,by simp⟩
  intro g i v
  obtain ⟨v',v''⟩ := r.high v
  obtain ⟨k,f',rfl⟩ := s.lines.cover ((b v' v'').mp v)
  exact ⟨k,Nat.lt_succ_of_le (s.lines.prior f' l (inc.le_iff_le.mp v')),rfl⟩

end
end R5Series.Rows
