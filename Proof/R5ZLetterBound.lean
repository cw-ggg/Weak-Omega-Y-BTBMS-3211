import R5ZLetterGuard

/-! 接入上界。任意四切口开始的整个后缀严格小于上方全高词的帽。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r v : Expr} {j i : ℕ} {d : List ℕ}

theorem strict_difference (u : Strong s) (h : AllHigh r) (w : 2+j < len s)
    (m : s.val[2+j] = 4) (l : Dynamics.Lex s r) :
    ∃ i, 1 < i ∧ i < len r ∧ Same (code s) (code r) i ∧ (code s).Short i (code r) i i := by
  rcases first_difference (code s) (code r) (min (len s) (len r)) with e|⟨i,y,b,c⟩
  · rcases lt_or_ge (len s) (len r) with f|f
    · rw [min_eq_left f.le] at e
      have k := List.prefix_iff_eq_take.mp (word_prefix e f.le)
      have b := congrArg (fun a => a[2+j]?) k
      simp only [List.getElem?_eq_getElem w,List.getElem?_take,m] at b
      have z := h.strict (i:=2+j) (by omega) (w.trans f)
      rw [if_pos w,List.getElem?_eq_getElem (w.trans f)] at b
      exact (z.ne (Option.some.inj b)).elim
    rw [min_eq_right f] at e
    rcases f.eq_or_lt with a|a
    · obtain rfl := code_injective (e.eq ((code_n _).trans a.symm) (code_n _))
      exact (lex_asymm l l).elim
    exact (lex_asymm l (prefix_strict (word_prefix e.symm f) a)).elim
  rcases c with c|c
  · refine ⟨i,?_,by omega,b,c⟩
    exact lt_of_not_ge fun z => c.2 ((u.pre.trans h.pre.symm).match_col (Nat.lt_succ_of_le z) _)
  exact (lex_asymm l (short_lex (by omega) (by omega) b.symm c)).elim

theorem suffix_bound (u : Strong s) (q : Relative s) (h : AllHigh r) (p : Cap r d)
    (l : Dynamics.Lex s r) (w : 2+j < len s) (m : s.val[2+j] = 4) :
    List.Lex (· < ·) (s.val.drop (2+j)) d := by
  obtain ⟨v,x,b,rfl⟩ := p
  obtain ⟨t,a,z,_⟩ := four_suffix u q j w m
  obtain ⟨i,c,y,e,f⟩ := strict_difference u h w m l
  have left := (code_n _).symm.trans b.left
  have k := b.anchor h
  have d : Same (code t) (code v) 3 := by
    apply code_front (front:=[1,2,4]) (tail:=s.val.drop (2+j+1)) (tail':=v.val.drop 3)
    · rw [z,List.drop_eq_getElem_cons w,m];rfl
    exact (List.take_append_drop 3 v.val).symm.trans (by rw [k.first])
  have g := ins_guard (r₀:=1) a q ((a.same (by decide : 1 < 2)).mp ((u.pre (by decide : 1 < 2)).mpr (base_peak 0).bit)) le_rfl
  have r := guard_cap b (h.tall b.cut (by omega)) (by omega) e c f g d
  have y : v.val.take 2 = [1,2] := by simpa [List.take_take] using congrArg (List.take 2) k.first
  change List.Lex (· < ·) t.val v.val at r
  rw [z,←List.take_append_drop 2 v.val,y] at r
  exact List.lex_cons_iff.mp (List.lex_cons_iff.mp r)
end R5Z.Letter
