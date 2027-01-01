import R5ZLetterFinish

/-! 一个无 2 单根词的强代表没有 4。末列前驱中已有一次从 1 出发的高要求。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r : Expr} {x i j : ℕ} {h : Addr}

theorem four_forbid (u : Strong t) (l : 1 < j) (w : j < len t) (m : t.val[j] = 4)
    (r : (code t) h i j) (v : 1 ≤ i) (f : 1 < i ∨ second < h) : False := by
  let s := Dynamics.take t (j+1)
  have a : len s = j+1 := List.length_take.trans (min_eq_left w)
  have z : s.val = s.val.take j ++ [4] := by
    change t.val.take (j+1) = (t.val.take (j+1)).take j ++ [4]
    rw [List.take_take,min_eq_left (Nat.le_succ _),List.take_succ_eq_append_getElem w,m]
  have k := u.take (by omega : 2 < j+1) w
  have y : (code s) h i j := by unfold s;rw [code_take];exact take_bit.mpr ⟨Nat.lt_succ_self _,r⟩
  rcases f with q|q
  · exact four_drop k a z l q y
  obtain rfl := v.eq_or_lt.resolve_right (fun e => four_drop k a z l e y)
  obtain ⟨_,_,p⟩ := (split_last _ _).resolve_left (fun b => b y)
  have d := k.cross.active p le_rfl y
  obtain rfl := d.eq_or_lt.resolve_right (fun e => four_drop k a z l e p.bit)
  exact four_low k a z l p ⟨_,_,p.edge_iff.mpr ⟨Loc.head _ _ _,q.trans_le (p.high y).1⟩,le_rfl,.inr gap⟩

theorem open_high (u : Strong t) (v : NoTwo s) (p : OpenRoot s t) : AllHigh t := by
  obtain ⟨x,b⟩ := p
  have a := v.tall b.cut (by rw [←code_n,b.left];omega)
  have d := b.division (code_order _) a
  have y := (code_n _).symm.trans b.width
  refine ⟨u,?_⟩
  intro j l w
  refine (u.high l w).lt_of_ne (fun m => ?_)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rcases (show i ≤ x by omega).eq_or_lt with rfl|f
  · obtain ⟨_,_,_,_,p,q,h⟩ := b.lower
    have z : q.down second 1 (i+1) := h.carry (Nat.lt_succ_self _) (tall_down a p)
    apply four_low u y _ l q
    · exact ⟨_,_,z,le_rfl,.inr gap⟩
    have r := List.take_succ_eq_append_getElem w
    rw [m.symm,List.take_of_length_le (by exact y.le)] at r
    exact r
  have c := v.tall (i:=i) (by omega) (by rw [←code_n,b.left];omega)
  obtain ⟨k,g,z,t,rfl|⟨_,r⟩⟩ := c
  · exact four_forbid u l w m.symm (d.slide.carry f z) le_rfl (.inr (Addr.strict d.slide.strict t))
  exact four_forbid u l w m.symm (d.slide.carry f r) (Nat.succ_pos _) (.inl (Nat.succ_lt_succ (lt z)))

theorem Project.standard (p : Project t r) (u : Strong t) (q : Relative t) : Generated r := by
  obtain ⟨v,k,f⟩ := crown_normal u q
  obtain rfl := p.unique k
  rcases f with ⟨_,h⟩|⟨_,h⟩
  · exact h ▸ (spec t).1
  have y : Dynamics.take (normal t) (len r) = r := Subtype.ext (by
    change (normal t).val.take r.val.length = _;rw [h,List.take_left])
  exact y ▸ (spec t).1.take (len r)

theorem high_above_four {v : Expr} (u : AllHigh v) (k : 2 ≤ len s) (l : Dynamics.Lex s v)
    (y : ∃ w, t.val = s.val ++ 4 :: w) : Dynamics.Lex t v := by
  obtain ⟨w,h⟩ := y
  change Earlier t.val v.val;rw [h]
  rcases first_change l with ⟨x,b,f⟩|⟨a,i,j,d,g,e,f,m⟩
  · have z : len s < len v := by unfold len;rw [f];simp
    have r := u.strict k z
    have e : x = v.val[len s] := by
      have a := congrArg (List.drop (len s)) f
      rw [List.drop_eq_getElem_cons z] at a
      conv at a => rhs;unfold len;rw [List.drop_left]
      exact (List.cons.inj a).1.symm
    rw [f];exact (append_iff _).mpr (.rel (by rwa [e]))
  rw [e,f,List.append_assoc];exact (append_iff _).mpr (.rel m)

theorem ExactCopy.stop_four {v : Expr} (b : ExactCopy s v x) (u : Strong t) (q : Relative t)
    (y : ∃ w, t.val = v.val ++ 4 :: w) : (normal t).val = s.val ++ t.val.tail := by
  have g : Dynamics.Lex v t := by
    obtain ⟨_,h⟩ := y
    exact prefix_strict ⟨_,h.symm⟩ (by rw [h];simp)
  obtain ⟨r,k,f⟩ := crown_normal u q
  have e : r = s := by
    rcases lex_trichotomy r s with l|l|l
    · apply False.elim
      apply k.2.2 _ b.project.1 l
      rcases b.test with z|⟨h,v,w,e⟩
      · exact .inl z
      exact .inr ⟨h,v,w,fun a => e (earlier_trans g a)⟩
    · exact l
    obtain ⟨h,d,w,e⟩ := k.2.1.resolve_left (b.project.1.not_one l)
    have m := ((open_iff h (k.standard u q)).mp w).1
    exact (e (high_above_four (open_high m h w) b.target.wide.le (b.above_roof h w l) y)).elim
  subst r
  rcases f with ⟨⟨i,z⟩,_⟩|⟨_,z⟩
  · have h := b.left
    have a := b.right
    obtain ⟨_,k⟩ := y
    have d := (code_n _).symm.trans z.left
    have c := (code_n _).symm.trans z.width
    unfold len at *;rw [k,List.length_append,List.length_cons] at c;omega
  exact z
end R5Z.Letter
