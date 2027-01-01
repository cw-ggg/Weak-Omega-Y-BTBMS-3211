import R5ZLetterEntry

/-! 冠的无标准性候选域。比较任意较大的试探词，只用 0 到 2 所在列的原生返回。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r v : Expr} {j x : ℕ}

def Roof (s : Expr) := ∃ w, s.val = 1 :: w ∧ ∀ a ∈ w, 2 < a

theorem Roof.cases (h : Roof s) : s.val = [1] ∨ NoTwo s := by
  obtain ⟨w,z,b⟩ := h
  cases w with
  | nil => exact .inl z
  | cons x w =>
    refine .inr ⟨by unfold len;rw [z];simp,?_,?_⟩
    · rw [z,List.tail_cons];exact fun y => (by decide : ¬2 < 1) (b 1 y)
    rw [z,List.mem_cons];exact fun y => lt_irrefl _ (b 2 (y.resolve_left (by decide)))

theorem roof_pre (s t : Expr) : (code s).Same (code t) 1 := by
  intro h i j l
  exact ⟨fun a => by have := lt a;omega,fun a => by have := lt a;omega⟩

theorem open_strict (p : NoTwo s) (q : NoTwo r) (f : OpenRoot s t) (g : OpenRoot r v)
    (l : Dynamics.Lex s r) : Dynamics.Lex t v := by
  obtain ⟨_,a⟩ := f
  obtain ⟨_,b⟩ := g
  exact split_order a b (p.tall a.cut (by rw [←code_n,a.left];omega))
    (q.tall b.cut (by rw [←code_n,b.left];omega)) (roof_pre _ _) l

theorem two_guard (e : Epsilon s) (w : j < len s) (m : s.val[j] = 2)
    (f : t.val = 1 :: s.val.drop j) (u : Strong t) : Guard (code s) (code t) 0 := by
  have p := two_peak e w m
  have b := p.left
  have v := p.bound
  have a := two_attached e p
  have k : Table.Free (code s) 1 (j-1) := by
    rw [Table.Free,Nat.add_sub_of_le b]
    intro g i y l t d z
    have := ((a (Nat.zero_le _) t d (bound z)).mp z).2;omega
  obtain ⟨B,h⟩ := k.omit (by omega)
  obtain ⟨r,rfl⟩ := (h.ordered (code_order s)).represent
  have y := ins_digits h
  rw [Nat.add_sub_of_le b] at y
  have q : r.val.take 1 = [1] := single_word (s:=Dynamics.take r 1)
    (List.length_take.trans (min_eq_left (by change 1 ≤ len r;rw [← code_n];exact h.size)))
  have z : r = t := Subtype.ext ((List.take_append_drop 1 r.val).symm.trans (by rw [q,←y,f];rfl))
  subst r
  exact ins_guard (r₀:=0) h (fun ⦃_ _ _⦄ _ v => (return_iff _).mpr e.1 v)
    ((u.pre (by decide : 1 < 2)).mpr (base_peak 0).bit) (by decide)

theorem roof_above (e : Epsilon s) (w : j < len s) (m : s.val[j] = 2) (p : Roof r)
    (h : Dynamics.Lex (Dynamics.take s j) r) : Dynamics.Lex s r := by
  have n := (two_peak e w m).left
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero n.ne'
  obtain ⟨l,z⟩ := R5Global.first_one (s:=⟨s,e.1⟩) e.single.1
  change s.val = 1 :: l at z
  obtain ⟨v,f,a⟩ := p
  change Earlier (s.val.take (b+1)) r.val at h
  rw [z,List.take_succ_cons,f] at h
  change Earlier s.val r.val
  rw [←List.take_append_drop (b+1) s.val,List.drop_eq_getElem_cons w,m,z,List.take_succ_cons,f]
  have t := List.lex_cons_iff.mp h
  generalize l.take b = k at t ⊢
  apply List.Lex.cons
  change Earlier (k ++ 2 :: l.drop (b+1)) v
  clear f h
  induction t with
  | nil => exact .rel (a _ List.mem_cons_self)
  | rel x => exact .rel x
  | cons _ ih => exact .cons (ih fun _ y => a _ (List.mem_cons_of_mem _ y))

theorem roof_bound (e : Epsilon s) (w : j < len s) (m : s.val[j] = 2)
    (f : t.val = 1 :: s.val.drop j) (u : Strong t) (p : Roof r) (y : NoTwo r)
    (h : Dynamics.Lex (Dynamics.take s j) r) (g : OpenRoot r v) : Dynamics.Lex t v := by
  have l := roof_above e w m p h
  obtain ⟨x,b⟩ := g
  have z := (code_n _).symm.trans b.left
  rcases first_difference (code s) (code r) (min (len s) (len r)) with a|⟨i,c,a,d⟩
  · rcases lt_or_ge (len s) (len r) with k|k
    · rw [min_eq_left k.le] at a
      exact (y.high ((word_prefix a k.le).subset (m ▸ List.getElem_mem w))).elim
    rw [min_eq_right k] at a
    rcases k.eq_or_lt with t|t
    · obtain rfl := code_injective (a.eq ((code_n _).trans t.symm) (code_n _))
      exact (lex_asymm l l).elim
    exact (lex_asymm l (prefix_strict (word_prefix a.symm k) t)).elim
  rcases d with d|d
  · have i0 : 0 < i := lt_of_not_ge fun k => d.2 ((roof_pre s r).match_col (Nat.lt_succ_of_le k) _)
    have k := y.tall b.cut (by omega)
    refine guard_cap b k (by omega) a i0 d (two_guard e w m f u) ?_
    have base : Same (code v) (base 0) 2 := by
      apply (roof_pre _ _).column
      intro g i a
      obtain rfl : i = 0 := by omega
      exact ⟨fun k => (b.cap k).antisymm (minG k) ▸ (base_peak 0).bit,
        fun k => ((base_peak 0).high k).1.antisymm (minG k) ▸ b.link⟩
    exact u.pre.trans base.symm
  exact (lex_asymm l (short_lex (by omega) (by omega) a.symm d)).elim
end R5Z.Letter
