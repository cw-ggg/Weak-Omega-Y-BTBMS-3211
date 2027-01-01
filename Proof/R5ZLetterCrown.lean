import R5ZLetterRead

/-! 直接冠第一步在 4 处停止的全部情形。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t : Expr} {d j : ℕ}

theorem thin_first (u : Thin s) (f : Failure.First (code s) 0 d j) : d = 1 ∧ j = 1 := by
  have g := f.over.width
  have b := f.over.start
  have y := f.over.bound_end
  have h := (f.within (code_order _)).2
  suffices z : d = 1 by omega
  by_contra k
  apply (f.last (code_order _)).last Nat.one_pos (by omega)
  intro g i t
  exact (u.attached (Nat.zero_le _) t (by omega) (by omega)).trans
    (u.attached (Nat.zero_le _) t le_rfl (by omega)).symm

theorem thin_generated (u : Thin s) (q : Relative s) :
    Generated s ↔ ¬ (code s).Over 0 1 1 := by
  refine ⟨fun g b => (return_iff _).mpr g b,fun k => (return_iff _).mp ?_⟩
  intro r d j b
  obtain ⟨a,e,i,f⟩ := Failure.choose ⟨r,d,j,b⟩
  rcases Nat.eq_zero_or_pos a with rfl|t
  · obtain ⟨rfl,rfl⟩ := thin_first u f
    exact k f.over
  exact q t f.over

theorem seed_four : ∃ t : Expr, t.val = [1,2,4] ∧ Moved (base 0) (base 0) (code t) 0 1 1 := by
  obtain ⟨A,f⟩ := start_move 0
  obtain ⟨t,rfl⟩ := (moved_domain f).ordered.represent
  have p : (code t).Peak 2 second 1 := f.slide.peak (Single.push Nat.one_pos 1) (base_peak 0)
  have g : AnchorFour (code t) := ⟨f.pre,p.bit,fun t => (p.high t).1,
    fun _ l y => by rw [f.width] at y;omega⟩
  have z : t.val.length = 3 := (code_n _).symm.trans f.width
  exact ⟨_,(List.take_of_length_le z.le).symm.trans g.first,f⟩

theorem thin_four (u : Thin s) (q : Relative s) (y : s.val.take 3 = [1,2,4]) : Generated s := by
  apply (thin_generated u q).mpr
  intro e
  obtain ⟨t,z,m⟩ := seed_four
  have k : Same (code s) (code t) 3 := code_front (front:=[1,2,4])
    (tail:=s.val.drop 3) (tail':=[]) ((List.take_append_drop 3 s.val).symm.trans (by rw [y])) z
  obtain ⟨B,b,r,v⟩ := e.failed
  have g := slide_same (b.source u.pre.symm) m.slide (by decide)
    (r.trans (k.restrict (by decide)))
  exact v.2 ((g.trans k.symm).match_col (by decide : 2 < 3) _)

theorem crown_four (u : Strong s) (q : Relative s) (y : s.val.take 3 = [1,2,4]) :
    normal s = s ∧ Epsilon s ∧ OpenStrong s s := by
  have f := thin_four u.toThin q y
  have e := (normal_iff s s).mpr ⟨f,rfl⟩
  exact ⟨e,⟨f,u.fixed⟩,(strong_iff ⟨f,u.fixed⟩).mpr ⟨u,q,e⟩⟩

theorem crown_four_iff (u : Strong s) (q : Relative s) : normal s = s ↔ s.val.take 3 = [1,2,4] := by
  refine ⟨fun h => ?_,fun y => (crown_four u q y).1⟩
  have f := ((normal_iff _ _).mp h).1
  obtain ⟨t,z,m⟩ := seed_four
  have k := u.pre.trans m.pre.symm
  have x : Same (code s) (code t) 3 := by
    rcases k.tri with r|r|r
    · have l : len t = 3 := (code_n _).symm.trans m.width
      have a := short_lex u.wide (show 2 < len t by omega) k r
      have v := u.high (by decide : 2 ≤ 2) u.wide
      have b : s.val = 1 :: 2 :: s.val[2]'u.wide :: s.val.drop 3 := by
        have y : s.val.take 2 = [1,2] := by obtain ⟨_,g⟩ := u.start;rw [g];rfl
        exact (List.take_append_drop 2 s.val).symm.trans (by rw [y,List.drop_eq_getElem_cons u.wide];rfl)
      change Earlier s.val t.val at a;rw [b,z] at a
      have g : (s.val[2]'u.wide :: s.val.drop 3) < [4] := List.lex_cons_iff.mp (List.lex_cons_iff.mp a)
      rcases List.cons_lt_cons_iff.mp g with g|⟨_,g⟩
      · exact (v.not_gt g).elim
      exact (show ∀ w : Word, ¬Earlier w [] from fun _ l => by cases l) _ g |>.elim
    · exact k.column r
    exact ((thin_generated u.toThin q).mp f ⟨Nat.one_pos,Nat.one_pos,_,m.slide.source u.pre,k.symm,r⟩).elim
  have f' : code (Dynamics.take s 3) = code t := by
    rw [code_take];exact take_eq x (by rw [code_n];exact u.wide) m.width
  exact (congrArg Subtype.val (code_injective f')).trans z
end R5Z.Letter
