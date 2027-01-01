import R5ZLetterLow

/-! 只付 L 的第一次停止。补写父数加一，仅当实列是末列且读数恰为父数加一才只留冠。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r v w : Expr} {x p i : ℕ}

theorem extend_strong (u : Strong w) (l : 2 ≤ i) (k : i < len w) (b : len v = i+1)
    (m : Same (code w) (code v) i) (a : (code w).Short i (code v) i i) : Strong v := by
  have y : w.val.take i = v.val.take i := by
    have e : Dynamics.take w i = Dynamics.take v i := code_injective (by
      rw [code_take,code_take];exact m.cuts (by rw [code_n];omega) (by rw [code_n];omega))
    exact congrArg Subtype.val e
  have z : 4 ≤ v.val[i]'(by change i < len v;omega) := by
    by_contra! d
    have q := u.high l k
    have f : Dynamics.Lex v w := by
      have g : i < len v := by omega
      have e := (List.take_append_drop i v.val).symm.trans (congrArg (List.append (v.val.take i)) (List.drop_eq_getElem_cons g))
      have e' := (List.take_append_drop i w.val).symm.trans (congrArg (List.append (w.val.take i)) (List.drop_eq_getElem_cons k))
      exact (show ∀ a b c d : Word, a = c → b = d → Earlier c d → Earlier a b from by
        rintro _ _ _ _ rfl rfl y;exact y) _ _ _ _ e e' (by rw [←y];exact (append_iff _).mpr (.rel (d.trans_le q)))
    exact lex_asymm f (short_lex k (by omega) m a)
  have e := List.take_succ_eq_append_getElem (by change i < len v;omega : i < v.val.length)
  rw [List.take_of_length_le (show v.val.length ≤ i+1 from b.le),←y] at e
  generalize f : v.val[i]'(by change i < len v;omega) = n at e z
  have thin : Thin (Dynamics.take w i) := by
    rcases l.eq_or_lt with rfl|l
    · obtain ⟨a,e⟩ := u.start
      have z : (Dynamics.take w 2).val = [1,2] := by change w.val.take 2 = _;rw [e];rfl
      exact ⟨⟨[],z⟩,by rw [z];simp⟩
    exact (u.take l k.le).toThin
  obtain ⟨r,h⟩ := thin.start
  change w.val.take i = _ at h
  have no := thin.tail
  change 1 ∉ (w.val.take i).tail at no
  rw [h] at e no
  refine ⟨⟨⟨r ++ [n],e⟩,?_⟩,by omega,?_⟩
  · rw [e];simp at no ⊢;exact ⟨no,by omega⟩
  intro j l y'
  rcases (show j ≤ i by omega).eq_or_lt with rfl|a'
  · exact f ▸ z
  have h' := congrArg (fun l => l[j]?) y
  simp only [List.getElem?_take,if_pos a',List.getElem?_eq_getElem (a'.trans k),List.getElem?_eq_getElem y'] at h'
  exact (Option.some.inj h') ▸ u.high l (a'.trans k)

theorem Pause.project (g : Pause s t w x p) (k : Strong w) :
    ∃ r : Expr, r.val = s.val ++ [s.val[p]'g.old + 1] ∧ Project w r ∧
    (OpenRoot r w ↔ len w = len t+1 ∧ w.val[len t]'g.fresh = t.val[p+1]'g.parent.path.lt+1) := by
  obtain ⟨r,v,y,h,o,c,b⟩ := g.corrected
  have d : len r = len s+1 := by unfold len;rw [y,List.length_append];rfl
  refine ⟨_,y,?_,?_⟩
  · have a := roof_of (Nat.zero_lt_of_lt h.wide) h.single h.high
    refine ⟨a,.inr ⟨h,_,o,g.lower_ok c⟩,?_⟩
    intro z _ l test
    obtain ⟨e,t',f,q⟩ := test.resolve_left (a.not_one l)
    obtain ⟨j,u⟩ := o
    obtain rfl := Nat.succ.inj (((code_n _).trans d).symm.trans u.left)
    obtain ⟨B,m,_⟩ := u.ceiling (code_order _) (h.tall u.cut (by omega))
    obtain ⟨z',rfl⟩ := (m.ordered (code_order _) (code_order _)).represent
    have n : len t = len s+1 := by rw [g.left,g.right]
    have pr : Same (code w) (code z') (len t) := by
      have a : (code v).Same (code t) (len t) := code_front c (tail':=[]) (List.append_nil _).symm
      exact g.before.trans (a.symm.trans (by rw [n];exact m.pre.symm))
    have big := g.large b m.slide pr
    have l' := (code_n _).symm.trans m.width
    have z'₀ : ExactCopy r z' (len s) := ⟨h,extend_strong k g.target.wide.le g.fresh (by omega) pr big,d,l',m.slide⟩
    exact q (earlier_trans (short_lex g.fresh (by omega) pr big) (z'₀.above_roof e f l))
  constructor
  · intro f
    obtain rfl := (open_exists h).unique f o
    have a := g.word
    have b := congrArg (List.drop (len t)) (a.symm.trans c)
    unfold len at b
    rw [List.drop_left,List.drop_left] at b
    exact ⟨by unfold len;rw [c,List.length_append];rfl,(List.cons.inj b).1⟩
  rintro ⟨m,n⟩
  have a := g.word
  rw [List.drop_eq_nil_of_le (show w.val.length ≤ len t + 1 from m.le),n,←c] at a
  rwa [show w = v from Subtype.ext a]

theorem Pause.finish (g : Pause s t w x p) (u : Strong w) (q : Relative w) :
    (normal w).val = (s.val ++ [s.val[p]'g.old + 1]) ++
      (if len w = len t+1 ∧ w.val[len t]'g.fresh = t.val[p+1]'g.parent.path.lt+1
       then [] else w.val.tail) := by
  obtain ⟨r,y,k,f⟩ := g.project u
  obtain ⟨v,h,z⟩ := crown_normal u q
  obtain rfl := h.unique k
  rw [←y]
  rcases z with ⟨b,l⟩|⟨b,l⟩
  · rw [if_pos (f.mp b),List.append_nil,l]
  rw [if_neg (mt f.mpr b)];exact l
end R5Z.Letter
