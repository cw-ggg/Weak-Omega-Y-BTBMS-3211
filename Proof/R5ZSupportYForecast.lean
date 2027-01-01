import R5ZSupportYShift
import R5ZThinLocal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}

theorem pre_le (e : v <+: w) : v ≤ w := by
  rcases e.length_le.eq_or_lt with a|a
  · exact le_of_eq (e.eq_of_length a)
  exact le_of_lt (show v < w from prefix_strict e a)

theorem Witness.thin (g : Witness s t d) : Thin t := by
  obtain ⟨v,rfl,h⟩ := g.block
  exact ⟨⟨_,g.raw⟩,by rw [g.raw];simp;exact fun y => (by decide : ¬4 < 1) (h _ y)⟩

theorem Witness.width (g : Witness s t d) : len t = d.length+2 := by
  unfold len;rw [g.raw];simp

theorem Witness.anchor (g : Witness s t d) (b : 1+L < len t) : (code s).Anchor (code t) 1 L := by
  apply Anchor.basic (code_order _) (g.strong.pre.trans g.thin.pre.symm)
  intro h i l
  exact (g.strong.attached (Nat.zero_le _) l le_rfl (by rw [code_n];have := g.strong.wide;omega)).trans
    (g.thin.attached (Nat.zero_le _) l (by omega) (by rwa [code_n])).symm

theorem Witness.predict (g : Witness s t d) (h : 0 < L) (b : 1+L < len t) :
    ∃ r : Expr, (code s).Slide (code r) 1 L (len s) ∧ len r = len s+L ∧
      Same (code r) (code t) (1+L+1) ∧ t.val ≤ r.val := by
  have y := g.strong.wide
  obtain ⟨B,w,p,k,o⟩ := (g.anchor b).extend (by omega : 1 ≤ len s-1)
  obtain ⟨r,rfl⟩ := (o (code_order _) (code_order _)).represent
  rw [Nat.sub_add_cancel (by omega : 1 ≤ len s)] at k
  rw [code_n] at w
  have z := g.width
  have m := g.wide
  refine ⟨_,k,by omega,p,?_⟩
  rcases first_difference (code r) (code t) (len t) with e|⟨i,l,f,u⟩
  · exact pre_le (word_prefix e.symm (by omega))
  rcases u with u|u
  · have a : 1+L < i := lt_of_not_ge fun q => u.2 (p.match_col (Nat.lt_succ_of_le q) _)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : L ≤ i)
    exact (g.safe L h (by omega) (k.restrict (by omega : j+1 ≤ len s)) f u).elim
  exact le_of_lt (show t.val < r.val from short_lex l (by omega) f.symm u)

theorem drop_le (e : v.take n = w.take n) (b : v ≤ w) : v.drop n ≤ w.drop n := by
  apply le_of_not_gt;intro h;apply b.not_gt
  change Earlier w v
  rw [←List.take_append_drop n w,←List.take_append_drop n v,e]
  exact (append_iff _).mpr h

theorem Witness.weak_bound (g : Witness s t d) (h : 0 < L) (b : 1+L < len t)
    (f : Flat (code t) L) (e : num t.val (1+L) = m+1) (p : 0 < m) :
    t.val.drop (1+L+1) ≤ (s.val.drop 2).map (· + (m-1)) := by
  obtain ⟨r,k,w,z,y⟩ := g.predict h b
  have a : Dynamics.take t (1+L+1) = Dynamics.take r (1+L+1) := code_injective (by
    rw [code_take,code_take];exact z.symm.cuts (by rw [code_n];omega) (by rw [code_n];have := g.strong.wide;omega))
  apply (drop_le (congrArg Subtype.val a) y).trans
  apply le_of_eq
  have w' : r.val.length = s.val.length+L := w
  apply List.ext_getElem (by rw [List.length_map,List.length_drop,List.length_drop];omega)
  intro i q u
  rw [List.length_map,List.length_drop] at u
  have x : 2+i < len s := by unfold len;omega
  have x' : 2+i+L < len r := by omega
  have e' := same_num z (by omega) b (Nat.lt_succ_self _)
  have l := flat_digit k g.strong (fun ⦃_ _⦄ h => f ((z (Nat.lt_succ_self _)).mp h)) (by omega) x x x'
  rw [List.getElem_drop,List.getElem_map,List.getElem_drop,←val_num (by omega),←val_num x,
    show 1+L+1+i = 2+i+L by omega]
  omega
end R5Z.Letter.SupportY
