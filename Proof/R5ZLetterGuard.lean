import R5ZLetterCut

/-! 在 2、4 处检验来自 1 的真实返回。删掉中段后，预报仍不能低于实际后缀。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
variable {s r v t : Expr} {A B X D : Table} {j y i m r₀ : ℕ} {J : Addr}

def Guard (A B : Table) (a : ℕ) := ∀ ⦃i⦄, a < i → ∀ ⦃X⦄, A.Slide X a 1 (i+1) →
  Same X B (i+1) → ¬ X.Short (i+1) B (i+1) (i+1)

theorem ins_guard (p : B.Ins A (r₀+1) m) (v : Failure.Local A r₀) (y : B G 0 1) (b₀ : r₀ ≤ 1) : Guard A B r₀ := by
  intro i l X k a d
  obtain ⟨C,b,e⟩ := Ins.build ((p.same.trans (a.symm.restrict (by omega))) : Same A X (r₀+1))
    (d:=m) (by have := p.size;have := p.width;omega) (by have := bound ((a (by omega : 1 < i+1)).mpr y);omega)
  have eq := b.cmp p e a (by omega)
  have z := Slide.strict_lt (b.restricts _) (p.restricts _) (by omega : r₀+1 < i+1) eq d
  have join := k.join (b.restricts (i+2)) (by intro i w;unfold push;split <;> omega)
  have f : push (r₀+1) m ∘ push r₀ 1 = push r₀ (1+m) := by
    funext i;simp only [Function.comp_apply,push];split_ifs <;> omega
  rw [f] at join
  rw [Nat.add_assoc] at eq z
  exact v le_rfl ⟨by omega,l,C,join,eq,z⟩

theorem guard_forbidden (q : Split (code r) D r₀ J y) (tall : TallAt (code r) r₀ J y)
    (b : j ≤ y) (u : Same (code s) (code r) j) (l : r₀ < j)
    (d : (code s).Short j (code r) j j) (k : Guard (code s) B r₀) (h : Same B D (j+1)) :
    ¬ D.AtMost B (j+1) := by
  intro e
  have p := ((q.division (code_order _) tall).slide.restrict b).source u
  obtain ⟨C,a⟩ := move_last p l
  obtain ⟨F,Y,g,v,f⟩ := q.lower_at (code_order _) tall b u d (code_order _)
  have z := a.pre.trans v
  apply k l a.slide (a.pre.trans h.symm)
  suffices z : C.Short (j+1) D (j+1) (j+1) from z.trans_dom e
  rcases f with ⟨f,r⟩|⟨e,r⟩
  · exact (Slide.strict_lt a.slide g l z f).trans_dom r
  rcases z.tri with y|y|y
  · exact y.trans r
  · exact y.dom.trans_earlier r
  exact ((Slide.reflect_lt g a.slide l z.symm y).2.not_ge e).elim

theorem guard_cap (q : Split (code r) (code v) r₀ J y) (tall : TallAt (code r) r₀ J y)
    (b : j ≤ y) (u : Same (code s) (code r) j) (l : r₀ < j)
    (d : (code s).Short j (code r) j j) (k : Guard (code s) (code t) r₀)
    (a : Same (code t) (code v) (r₀+1+1)) : Dynamics.Lex t v := by
  have w := (code_n _).symm.trans q.width
  have z := guard_forbidden q tall b u l d k
  rcases first_difference (code t) (code v) (min (len t) (j+1+1)) with e|⟨i,c,r,f⟩
  · have h : len t < j+1+1 := by
      by_contra! f
      rw [min_eq_right f] at e;exact z (e.restrict (Nat.le_succ _)) (e.symm.match_col (Nat.lt_succ_self _) _).dom
    rw [min_eq_left h.le] at e
    exact prefix_strict (word_prefix e (by omega)) (by change len t < len v;omega)
  have h : r₀+1+1 ≤ i := by
    by_contra! f'
    exact f.elim (fun y => y.2 (a.match_col f' _)) (fun y => y.2 (a.symm.match_col f' _))
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rcases f with f|f
  · exact short_lex (by omega) (by omega) r f
  rcases (show n ≤ j by omega).eq_or_lt with rfl|g
  · exact (z r f.1).elim
  exact (k (by omega) (((q.division (code_order _) tall).slide.restrict (g.trans_le b)).source
    (u.restrict g)) r.symm f).elim
end R5Z.Letter
