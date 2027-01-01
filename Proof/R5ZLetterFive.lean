import R5ZLetterPause

/-! 在冠后试添 3，校正分列恰为冠的直接像再接 5。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r v w : Expr} {x i : ℕ}

theorem open_front (b : Split (code r) (code v) 0 G x) : (code v).Same (base 0) 2 := by
  apply (roof_pre _ _).column
  intro g i l
  obtain rfl : i = 0 := by omega
  exact ⟨fun y => ((b.cap y).antisymm (minG y)) ▸ (base_peak 0).bit,
    fun y => (((base_peak 0).high y).1.antisymm (minG y)) ▸ b.link⟩

theorem open_copy (h : NoTwo s) (f : Generated s) : ∃ t x, ExactCopy s t x := by
  obtain ⟨v,o,_⟩ := open_exists h
  have k := ((open_iff h f).mp o).1
  obtain ⟨x,b⟩ := o
  have z := (code_n _).symm.trans b.left
  have y := (code_n _).symm.trans b.width
  obtain ⟨B,m,a⟩ := b.ceiling (code_order _) (h.tall b.cut (by omega))
  obtain ⟨t,rfl⟩ := (m.ordered (code_order _) (code_order _)).represent
  have g := (code_n _).symm.trans m.width
  refine ⟨_,_,h,?_,z,g,m.slide⟩
  by_cases e : Match (code v) (x+1) (code t) (x+1) (x+1)
  · rwa [←code_injective (m.pre.symm.forced b.width m.width e)]
  have hi := h.wide
  exact extend_strong (i:=x+1) k (by omega) (by omega) g m.pre.symm ⟨a,e⟩

theorem two_last (u : NoTwo s) (h : 0 < len s) : (code (snoc s h 1)).Peak (len s) G 0 := by
  obtain ⟨g,i,p,e⟩ := snoc_down h 0
  have z : p.down.Blank (len s) := by rw [e];exact snoc_blank h
  rcases Nat.eq_zero_or_pos i with rfl|l
  · obtain rfl := zero_blank p z;exact p
  obtain ⟨_,b⟩ := (u.tall l p.left).path
  have f : (code (snoc s h 1)).Same (code s) (len s) := code_front (front:=s.val)
    (tail:=[2]) (tail':=[]) rfl (List.append_nil _).symm
  exact (z ((p.left_iff l).mpr ((f p.left).mpr b))).elim

theorem ExactCopy.append_five (b : ExactCopy s t x) :
    ∃ r v : Expr, r.val = s.val ++ [3] ∧ NoTwo r ∧ OpenRoot r v ∧ v.val = t.val ++ [5] := by
  have l := b.left
  have w := b.right
  have h := Nat.zero_lt_of_lt b.source.wide
  let r := snoc s h 2
  have f : r.val = s.val ++ [3] := rfl
  have n : len r = len s+1 := by unfold len;rw [f,List.length_append];rfl
  have u : NoTwo r := by
    obtain ⟨_,e,m⟩ := roof_of h b.source.single b.source.high
    refine ⟨by omega,?_,by rw [f,List.mem_append];simp [b.source.high]⟩
    rw [f,e];simp;exact fun y => (by decide : ¬2 < 1) (m _ y)
  obtain ⟨v,⟨i,g⟩,_⟩ := open_exists u
  have y := Nat.succ.inj (g.left.symm.trans ((code_n _).trans n))
  subst i
  refine ⟨_,_,f,u,⟨_,g⟩,?_⟩
  have pre : (code s).Same (code r) (len s) := code_front (tail:=[]) (List.append_nil _).symm f
  have k := (g.division (code_order _) (u.tall g.cut (by omega))).slide.source pre
  have m : Same (code v) (code t) (len s+1) := by
    rw [l] at k ⊢;exact slide_same k b.slide (Nat.zero_le _) (b.pre g).symm
  have tv : v.val.take (len s+1) = t.val := by
    have z : Dynamics.take v (len s+1) = t := code_injective (by
      rw [code_take];exact take_eq m (by rw [g.width];omega) (by rw [code_n,w,l]))
    exact congrArg Subtype.val z
  obtain ⟨_,_,_,_,p,q,y⟩ := g.lower
  obtain ⟨_,_,p',z⟩ := snoc_down h 1
  obtain ⟨rfl,rfl⟩ := p.unique p'
  obtain ⟨v',a,e,j,d⟩ := R5Global.last_peak ((code_n _).symm.trans g.width) q
  rw [z,e] at y
  have a' : len v' = len s+1+1 := by rw [←code_n,←e,q.down_n]
  have peak : (code v').Peak (len s+1) second 1 := y.peak (Single.push h 1) (two_last b.source h)
  have pre' : Same (code v') (base 0) 2 := by
    rw [←e];exact (q.down_same.restrict (by omega)).trans (open_front g)
  have c : Cross (code v') 1 1 := by
    intro k i j w l z
    obtain rfl : i = 0 := by omega
    have p : (code v') k 0 1 := by
      rcases l.eq_or_lt with rfl|t
      · exact z
      by_contra b
      obtain ⟨_,_,f,g,_⟩ := code_order _ t Nat.one_pos z b
      omega
    exact ⟨((base_peak 0).high ((pre' (by decide : 1 < 2)).mp p)).1.antisymm (minG p),Nat.one_pos⟩
  have no : ∀ {k i}, 1 < i → ¬(code v') k i (len s+1) := by
    intro k i w z
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨_,t,_⟩ := (y.back (Nat.lt_succ_self _) (Nat.lt_of_succ_lt_succ (lt z)) (Scale.Group.last y.strict a) z).2
    obtain rfl := ((two_last b.source h).high t).1.antisymm (minG t)
    have := ((two_last b.source h).high t).2 rfl;omega
  have r' := four_last a' ((pre' (by decide : 1 < 2)).mpr (base_peak 0).bit) c peak no
  have r := congrArg List.getLast? (j.symm.trans r')
  simp at r
  rw [d,tv];congr 2;omega
end R5Z.Letter
