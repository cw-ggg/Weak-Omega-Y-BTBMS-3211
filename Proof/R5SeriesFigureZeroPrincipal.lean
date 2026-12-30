import R5SeriesFigureZeroAdd

/-! 全体正指标上，加法主项恰对应局部底行连通。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Series.Figure.Gate.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5Global.Level (Slice)
open R5Global.Exponents (Shift)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal
open scoped Ordinal
variable {K i : ℕ} {u v w : GeneratedExpr} {z t x : Cut} {p q : Data}

theorem split_two (s : List ℕ) : ∃ a b, s = a ++ b ∧ 2 ∉ a ∧ (b = [] ∨ ∃ t, b = 2 :: t) := by
  induction s with
  | nil => exact ⟨[],[],rfl,by simp,.inl rfl⟩
  | cons n s ih =>
    by_cases h : 2 = n
    · subst n;exact ⟨[],_,rfl,by simp,.inr ⟨_,rfl⟩⟩
    obtain ⟨a,b,rfl,e,f⟩ := ih;exact ⟨n::a,b,rfl,by simp [h,e],f⟩

noncomputable section

theorem prefix_short (a : Short K (raw v z)) (l : 2 < i) (m : i ≤ v.val.val.length) :
    ∃ u t, Short K (raw u t) ∧ u.val.val = v.val.val.take i ∧ R t ≤ R z := by
  let u : GeneratedExpr := ⟨_,v.property.take i⟩
  have s : Slice K (board u) := by
    rw [show board u = (board v).take i from code_take _ _];exact Shift.cut (slice a).1 l.le
  have k : 0 < wt 2 (board u) := wt_pos (by
    rw [board,code_n];change 2 < (v.val.val.take i).length;rw [List.length_take,min_eq_left m];exact l)
  have d : wt 2 (board u) ≤ R z := by
    apply le_of_not_gt
    intro e
    have t := (isNormal_mul_right (root_positive K)).strictMono ((isNormal_opow one_lt_omega0).strictMono e)
    have f : rho v < rho u := by rw [a.1.info.2,← core u,s.rank];exact t
    exact (pre_le v.val.val i).not_gt ((R5Global.less _ _).mp f)
  obtain ⟨w,t,f,b⟩ := Short.exists K k (d.trans_lt ((Nest.rank_lt _ _).mpr a.2))
  obtain rfl := identified s b.1 f.symm
  exact ⟨_,_,b,rfl,f.trans_le d⟩

theorem cover (a : Short K (raw v z)) :
    ∃ u t, Short K (raw u t) ∧ Clean u.val.val ∧ R t ≤ R z ∧ R z < R t * ω := by
  obtain ⟨r,s,h,e,k⟩ := split_two (v.val.val.drop 3)
  let q := v.val.val.take 3 ++ r
  have m : (v.val.val.take 3).length = 3 := by
    have y : 2 < v.val.val.length := (lower a).1;rw [List.length_take,min_eq_left y]
  have y : 2 < q.length := by unfold q;rw [List.length_append,m];omega
  have c : v.val.val = q ++ s := by
    unfold q;rw [List.append_assoc,← h,List.take_append_drop]
  have u : q.length ≤ v.val.val.length := by rw [c,List.length_append (as:=q) (bs:=s)];omega
  obtain ⟨w,t,b,f,d⟩ := prefix_short a y u
  rw [c,List.take_left] at f
  have g : Clean w.val.val := by
    rw [f,Clean,show q = v.val.val.take 3 ++ r from rfl,List.drop_append_of_le_length m.ge,
      List.drop_eq_nil_of_le m.le,List.nil_append];exact e
  refine ⟨_,_,b,g,d,(below b g a.1).mpr ?_⟩
  rw [c,f]
  apply List.Lex.append_left
  rcases k with rfl|⟨s,rfl⟩
  · exact .nil
  exact .rel (by decide)

theorem principal (a : Short K (raw v z)) (c : Clean v.val.val) : IsPrincipal (· + ·) (R z) := by
  intro r s l h
  rcases (show 0 ≤ max r s from bot_le).eq_or_lt with e|e
  · have f : r = 0 := ((le_max_left r s).trans_eq e.symm).antisymm bot_le
    change r+s < _;rwa [f,zero_add]
  obtain ⟨u,t,w,b⟩ := Short.exists K e ((max_lt l h).trans ((Nest.rank_lt _ _).mpr a.2))
  obtain ⟨y,x,d,m,k,q⟩ := cover b
  exact (R5Global.cap_principal _ d.1.info.1 ((le_max_left r s).trans_lt (w.symm.trans_lt q))
    ((le_max_right r s).trans_lt (w.symm.trans_lt q))).trans_le
      (separated d m a c (k.trans_lt (w.trans_lt (max_lt l h))))

theorem principal_iff (a : Short K (raw v z)) : Clean v.val.val ↔ IsPrincipal (· + ·) (R z) := by
  refine ⟨principal a,fun m => ?_⟩
  obtain ⟨u,t,b,c,e,d⟩ := cover a
  obtain rfl := Anchor.eq_rank (e.eq_or_lt.resolve_right fun l => d.not_ge (R5Global.Ordinary.principal_le l m))
  obtain rfl : u = v := Subtype.ext (Subtype.ext ((b.1.equal a.1).mpr rfl));exact c

theorem ordinary_iff (a : Short K (raw v z)) : Clean v.val.val ↔ R5Global.Ordinary.Clean z := by
  rw [principal_iff a,R5Global.Ordinary.clean_iff,and_iff_right a.1.info.1]

theorem room (a : Short K (raw v z)) (c : Clean v.val.val) (l : R t < R z * ω) :
    ∃ x, x.val.val = R5Global.plus z.val.val t.val.val ∧ R x = R z + R t := by
  obtain ⟨_,g⟩ := R5Global.Ordinary.clean_room ((ordinary_iff a).mp c)
  exact g.add (l.trans_eq g.rank.symm)

end
end R5Series.Figure.Gate.Zero
