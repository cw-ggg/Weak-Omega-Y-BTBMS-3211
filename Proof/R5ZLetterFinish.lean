import R5ZLetterTerminal

/-! 直接读尽的冠。全程取直接像时，末列最大标给出原程序的等号判别。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r v : Expr} {x i : ℕ}

theorem ExactCopy.pre (u : ExactCopy s t x) {j : ℕ} (b : Split (code r) (code v) 0 G j) :
    (code t).Same (code v) 2 := by
  apply (roof_pre _ _).column
  intro g i l
  obtain rfl : i = 0 := by omega
  have a := (u.target.pre (by decide : 1 < 2)).mpr (base_peak 0).bit
  exact ⟨fun z => (((base_peak 0).high ((u.target.pre (by decide : 1 < 2)).mp z)).1.antisymm
    (minG z)) ▸ b.link,fun z => ((b.cap z).antisymm (minG z)) ▸ a⟩

theorem ExactCopy.test (u : ExactCopy s t x) : Test t s := by
  obtain ⟨v,⟨i,b⟩,_⟩ := open_exists u.source
  obtain rfl := Nat.succ.inj (b.left.symm.trans ((code_n _).trans u.left))
  have p := u.source.tall b.cut (by rw [u.left];omega)
  obtain ⟨B,m,k⟩ := b.ceiling (code_order _) p
  have y := u.pre b
  have q := slide_same u.slide m.slide (Nat.zero_le _) (y.trans (m.pre.symm.restrict (by have := b.cut;omega)))
  have j := m.pre.symm.trans (q.symm.restrict (Nat.le_succ _))
  have l := k.trans (q.symm.match_col (Nat.lt_succ_self _) _).dom
  have c := (code_n _).symm.trans b.width
  have d := u.right
  refine .inr ⟨u.source,v,⟨_,b⟩,fun lt => ?_⟩
  by_cases r : Match (code v) (i+1) (code t) (i+1) (i+1)
  · obtain rfl := code_injective ((j.column r).eq b.width ((code_n _).trans d))
    exact lex_asymm lt lt
  exact lex_asymm lt (short_lex (by omega) (by omega) j ⟨l,r⟩)

theorem ExactCopy.guard (u : ExactCopy s t x) : Guard (code s) (code t) 0 := by
  intro i l X g k p
  obtain ⟨_,_,_,a,_,_⟩ := p.witness
  have b := bound a
  rw [code_n,u.right] at b
  have e := slide_same g (u.slide.restrict (by omega)) (Nat.zero_le i) (k.restrict (by omega))
  exact p.2 (e.match_col (Nat.lt_succ_self _) _)

theorem ExactCopy.above_roof (u : ExactCopy s t x) (h : NoTwo r) (p : OpenRoot r v)
    (l : Dynamics.Lex s r) : Dynamics.Lex t v := by
  obtain ⟨j,b⟩ := p
  have g := h.tall b.cut (by rw [←code_n,b.left];omega)
  have z := (code_n _).symm.trans b.left
  have y := u.pre b
  have a := u.left
  rcases first_difference (code s) (code r) (min (len s) (len r)) with k|⟨i,c,m,d⟩
  · rcases lt_or_ge (len s) (len r) with f|f
    · rw [min_eq_left f.le,a] at k
      have q := slide_same (u.slide.source k.symm) ((b.division (code_order _) g).slide.restrict (by omega))
        (Nat.zero_le _) y
      have w := u.right
      have r := (code_n _).symm.trans b.width
      exact prefix_strict (word_prefix (by rw [w];exact q) (by omega)) (by unfold len at w r;omega)
    rw [min_eq_right f] at k
    rcases f.eq_or_lt with e|e
    · obtain rfl := code_injective (k.eq ((code_n _).trans e.symm) (code_n _))
      exact (lex_asymm l l).elim
    exact (lex_asymm l (prefix_strict (word_prefix k.symm f) e)).elim
  rcases d with d|d
  · have i0 : 0 < i := lt_of_not_ge fun k => d.2 ((roof_pre s r).match_col (Nat.lt_succ_of_le k) _)
    exact guard_cap b g (by omega) m i0 d u.guard y
  exact (lex_asymm l (short_lex (by omega) (by omega) m.symm d)).elim

theorem ExactCopy.project (u : ExactCopy s t x) : Project t s := by
  have p := roof_of (Nat.zero_lt_of_lt u.source.wide) u.source.single u.source.high
  refine ⟨p,u.test,?_⟩
  intro r _ l y
  obtain ⟨k,v,g,d⟩ := y.resolve_left (p.not_one l)
  exact d (u.above_roof k g l)

theorem ExactCopy.finish (u : ExactCopy s t x) (q : Relative t) :
    (AboveB t (x+1) → normal t = s) ∧
    (¬AboveB t (x+1) → (normal t).val = s.val ++ t.val.tail) := by
  obtain ⟨_,p,f⟩ := crown_normal u.target q
  obtain rfl := u.project.unique p
  rw [←u.terminal]
  exact ⟨fun h => (f.resolve_right (fun g => g.1 h)).2,fun h => (f.resolve_left (fun g => h g.1)).2⟩
end R5Z.Letter
