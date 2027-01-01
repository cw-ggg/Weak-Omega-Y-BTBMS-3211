import R5ZLetterRoof

/-! 冠投影。允许试探任意没有 1、2 的合法尾段，无需先做标准性测试。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r v : Expr} {j : ℕ}

def Test (t s : Expr) := s.val = [1] ∨ (NoTwo s ∧ ∃ v, OpenRoot s v ∧ ¬Dynamics.Lex t v)

def Project (t s : Expr) := Roof s ∧ Test t s ∧ ∀ r, Roof r → Dynamics.Lex s r → ¬ Test t r

theorem Project.unique (a : Project t s) (b : Project t r) : s = r := by
  rcases lex_trichotomy s r with h|h|h
  · exact (a.2.2 _ b.1 h b.2.1).elim
  · exact h
  exact (b.2.2 _ a.1 h a.2.1).elim

theorem Roof.not_one (p : Roof s) (l : Dynamics.Lex s r) : r.val ≠ [1] := by
  obtain ⟨_,f,_⟩ := p
  intro g
  change Earlier s.val r.val at l
  rw [f,g] at l
  cases List.lex_cons_iff.mp l

theorem roof_of (v : 0 < len s) (a : 1 ∉ s.val.tail) (b : 2 ∉ s.val) : Roof s := by
  obtain ⟨w,z,k⟩ := s.property.resolve_left (List.length_pos_iff.mp v)
  rw [z,List.tail_cons] at a;rw [z,List.mem_cons] at b
  refine ⟨w,z,?_⟩
  intro i t
  have g := k i t
  have f : i ≠ 1 := by rintro rfl;exact a t
  have h : i ≠ 2 := by rintro rfl;exact b (.inr t)
  omega

theorem open_project (p : NoTwo s) (f : OpenRoot s t) : Project t s := by
  have k := roof_of (Nat.zero_lt_of_lt p.wide) p.single p.high
  refine ⟨k,.inr ⟨p,t,f,fun l => lex_asymm l l⟩,?_⟩
  intro r _ l y
  obtain ⟨q,v,g,b⟩ := y.resolve_left (k.not_one l)
  exact b (open_strict p q f g l)

theorem idx_free (w : Word) : 2 ∉ w.take (w.idxOf 2) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    by_cases f : i = 2
    · rw [f,List.idxOf_cons_self];simp
    rw [List.idxOf_cons_ne w f,List.take_succ_cons,List.mem_cons];exact fun b => ih (b.resolve_left (Ne.symm f))

def crownPrefix (s : Expr) := Dynamics.take s (s.val.idxOf 2)

theorem two_project (e : Epsilon s) (m : 2 ∈ s.val) (f : t.val = fromTwo s.val) :
    Project t (crownPrefix s) ∧ ¬OpenRoot (crownPrefix s) t ∧ s.val = (crownPrefix s).val ++ t.val.tail := by
  have w := List.idxOf_lt_length_iff.mpr m
  have n := List.getElem_idxOf w
  have a := (two_peak e w n).left
  have z : OpenStrong s t := by rw [OpenStrong,if_pos m];exact f
  obtain ⟨u,q,y⟩ := (strong_iff e).mp z
  have k : Roof (crownPrefix s) := by
    apply roof_of _ _ (idx_free _)
    · change 0 < (s.val.take _).length;rw [List.length_take,min_eq_left w.le];exact a
    change 1 ∉ (s.val.take _).tail
    obtain ⟨v,g⟩ := R5Global.first_one (s:=⟨s,e.1⟩) e.single.1
    change s.val = _ at g
    have b := e.single.2
    obtain ⟨j,h⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
    rw [h,g,List.take_succ_cons,List.tail_cons]
    rw [g,List.tail_cons] at b
    exact fun t => b (List.mem_of_mem_take t)
  have c : Dynamics.Lex (crownPrefix s) s := by
    apply prefix_strict (List.take_prefix _ _)
    rw [List.length_take,min_eq_left w.le];exact w
  have b : rank (crownPrefix s) < rank t := (standard_lt_rank (e.1.take _) c).trans_eq (strong_rank e z).symm
  refine ⟨⟨k,?_,?_⟩,?_,?_⟩
  · rcases k.cases with h|p
    · exact .inl h
    obtain ⟨v,g,_⟩ := open_exists p
    obtain ⟨d,r,h⟩ := (open_iff p (e.1.take _)).mp g
    refine .inr ⟨p,v,g,fun o => ?_⟩
    exact b.not_ge (((rank_iff u.toThin q d.toThin r).mpr o).le.trans_eq ((normal_iff _ _).mp h).2.symm)
  · intro r p l t'
    obtain ⟨d,v,g,b⟩ := t'.resolve_left (k.not_one l)
    exact b (roof_bound e w n f u p d l g)
  · rintro ⟨x,p⟩
    have z : 1 < len (crownPrefix s) := by rw [←code_n,p.left];exact Nat.succ_lt_succ p.cut
    have d := k.cases.resolve_left (fun y => by unfold len at z;rw [y] at z;contradiction)
    exact b.ne (p.rank (d.tall p.cut (by rw [←code_n,p.left];omega))).symm
  rw [f,fromTwo,List.tail_cons];exact (List.take_append_drop _ _).symm

def Crown (t s : Expr) := ∃ p, Project t p ∧
  ((OpenRoot p t ∧ s = p) ∨ (¬OpenRoot p t ∧ s.val = p.val ++ t.val.tail))

theorem Crown.unique (a : Crown t s) (b : Crown t r) : s = r := by
  obtain ⟨_,p,y⟩ := a
  obtain ⟨_,q,g⟩ := b
  obtain rfl := p.unique q
  rcases y with ⟨z,rfl⟩|⟨z,h⟩ <;> rcases g with ⟨k,rfl⟩|⟨k,f⟩
  · rfl
  · exact (k z).elim
  · exact (z k).elim
  exact Subtype.ext (h.trans f.symm)

theorem crown_normal (u : Strong t) (q : Relative t) : Crown t (normal t) := by
  have f := open_normal u q
  have e := u.image
  unfold OpenStrong at f
  split at f
  · next m =>
      obtain ⟨p,k,b⟩ := two_project e m f
      exact ⟨_,p,.inr ⟨k,b⟩⟩
  next m => exact ⟨_,open_project ⟨e.wide,e.single.2,m⟩ f,.inl ⟨f,rfl⟩⟩

theorem crown_iff (u : Strong t) (q : Relative t) : Crown t s ↔ Generated s ∧ rank s = rank t := by
  rw [←normal_iff];exact ⟨fun k => (crown_normal u q).unique k,fun e => e ▸ crown_normal u q⟩
end R5Z.Letter
