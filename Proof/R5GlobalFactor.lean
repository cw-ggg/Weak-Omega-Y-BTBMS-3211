import R5GlobalWeak

/-! 所有弱侧标准词的首次加法分解，加法主项的语法识别。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho Before)
open Ordinal
open scoped Ordinal
variable {s y t : GeneratedExpr}

theorem less (s t : GeneratedExpr) : rho s < rho t ↔ s.val.val < t.val.val :=
  typein_lt_typein Before

theorem le (s t : GeneratedExpr) : rho s ≤ rho t ↔ s.val.val ≤ t.val.val := by
  rw [← not_lt,← not_lt,less]

theorem positive (h : s.val.val ≠ []) : 0 < rho s := by
  let z : GeneratedExpr := ⟨_,s.property.take 0⟩
  rw [← OmegaY.PTO.rho_empty (s:=z) rfl,less]
  change [] < s.val.val
  cases u : s.val.val with
  | nil => exact (h u).elim
  | cons => exact List.Lex.nil

theorem first_one {s : GeneratedExpr} (h : s.val.val ≠ []) : ∃ l, s.val.val = 1 :: l := by
  obtain ⟨l,e,_⟩ := s.val.property.resolve_left h;exact ⟨l,e⟩

theorem split_one (w : List ℕ) : ∃ l r, w = l ++ r ∧ 1 ∉ l ∧ (r = [] ∨ ∃ v, r = 1 :: v) := by
  induction w with
  | nil => exact ⟨[],[],rfl,by simp,.inl rfl⟩
  | cons a w ih =>
    by_cases e : 1 = a
    · subst a;exact ⟨[],_,rfl,by simp,.inr ⟨_,rfl⟩⟩
    obtain ⟨l,r,rfl,u,v⟩ := ih
    exact ⟨a::l,r,rfl,by simp [u,e],v⟩

structure First (s y t : GeneratedExpr) : Prop where
  atom : Atom s.val.val
  raw : y.val.val = s.val.val ++ t.val.val
  small : rho t < rho s * ω
  rank : rho y = rho s + rho t
  top : rho y < rho s * ω

theorem before_cap (s t : GeneratedExpr) : s.val.val ++ t.val.val < s.val.val ++ [2] := by
  apply List.Lex.append_left
  rcases t.val.property with e|⟨l,e,_⟩
  · rw [e];exact .nil
  rw [e];exact .rel (by decide)

theorem factor (e : y.val.val ≠ []) : ∃ s t, First s y t := by
  obtain ⟨l,w⟩ := first_one e
  obtain ⟨a,b,h,g,m⟩ := split_one l
  let s : GeneratedExpr := ⟨_,y.property.take (1::a).length⟩
  have z : y.val.val = (1::a) ++ b := by rw [w,h];rfl
  have hs : s.val.val = 1::a := by change y.val.val.take _ = _;rw [z,List.take_left]
  have r : Atom s.val.val := by rw [hs];exact ⟨by simp,g⟩
  obtain ⟨v,k⟩ := atom_room r
  have d : rho s ≤ rho y := by rw [le,hs,z];exact le_of_not_gt (List.prefix_append (1::a) b).le
  have c : rho y < rho s * ω := by
    rw [← k.rank,less,k.raw,hs,z]
    apply List.Lex.append_left
    rcases m with rfl|⟨t,rfl⟩
    · exact .nil
    exact .rel (by decide)
  obtain ⟨t,j,q,u⟩ := k.interval d c
  exact ⟨s,t,r,j,q,u,c⟩

theorem First.short (h : First s y t) : t.val.val.length < y.val.val.length := by
  have := List.length_pos_iff.mpr h.atom.1;rw [h.raw,List.length_append];omega

theorem First.left (h : First s y t) : rho s ≤ rho y := by rw [h.rank];exact self_le_add_right _ _

theorem First.right (h : First s y t) : rho t < rho y := by
  have a : rho t ≤ rho y := by rw [h.rank];exact self_le_add_left _ _
  exact a.lt_of_ne (fun e => h.short.ne (congrArg (fun v : GeneratedExpr => v.val.val.length)
    ((typein_inj Before).mp e)))

theorem cap_principal (a : Ordinal.{0}) (u : 0 < a) : IsPrincipal (· + ·) (a * ω) := by
  rw [← Ordinal.iSup_natCast,(isNormal_mul_right u).map_iSup bddAbove_of_small]
  intro x y l r
  obtain ⟨n,k⟩ := Ordinal.lt_iSup_iff.mp l
  obtain ⟨m,d⟩ := Ordinal.lt_iSup_iff.mp r
  refine Ordinal.lt_iSup_iff.mpr ⟨n+m,?_⟩
  rw [Nat.cast_add,mul_add]
  exact (add_le_add_left k.le _).trans_lt ((isNormal_add_right _).strictMono d)

theorem cap_le (u : Atom s.val.val) (v : Atom y.val.val) (l : rho s < rho y) :
    rho s * ω ≤ rho y := by
  obtain ⟨z,h⟩ := atom_room u
  apply le_of_not_gt
  intro b
  obtain ⟨t,e,_,_⟩ := h.interval l.le b
  have a : t.val.val ≠ [] := fun eq => by
    rw [eq,List.append_nil] at e;exact (less _ _ |>.mp l).ne e.symm
  obtain ⟨w,f⟩ := first_one a
  obtain ⟨p,k⟩ := first_one u.1
  apply v.2
  rw [e,k,f];simp

theorem principal (v : Atom y.val.val) : IsPrincipal (· + ·) (rho y) := by
  intro a b l r
  obtain ⟨t,e,_⟩ := OmegaY.PTO.below (max_lt l r)
  by_cases empty : t.val.val = []
  · have q := e.symm.trans (OmegaY.PTO.rho_empty empty)
    have i : a = 0 := ((le_max_left a b).trans_eq q).antisymm bot_le
    change a + b < rho y; rwa [i,zero_add]
  obtain ⟨s,z,h⟩ := factor empty
  have u := e.symm.trans_lt h.top
  exact (cap_principal _ (positive h.atom.1) ((le_max_left _ _).trans_lt u)
    ((le_max_right _ _).trans_lt u)).trans_le (cap_le h.atom v (h.left.trans_lt (e.trans_lt (max_lt l r))))

theorem atom_iff (y : GeneratedExpr) : Atom y.val.val ↔
    0 < rho y ∧ IsPrincipal (· + ·) (rho y) := by
  refine ⟨fun h => ⟨positive h.1,principal h⟩,fun ⟨p,q⟩ => ?_⟩
  obtain ⟨s,t,h⟩ := factor (y:=y) (fun e => p.ne (OmegaY.PTO.rho_empty e).symm)
  rcases h.left.eq_or_lt with e|l
  · obtain rfl := (typein_inj Before).mp e;exact h.atom
  exact ((q l h.right).ne h.rank.symm).elim

end R5Global
