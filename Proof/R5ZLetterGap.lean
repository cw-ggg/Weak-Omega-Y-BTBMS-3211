import R5ZLetterParent

/-! 当前底父只付 L。源补父数加一后分列，目标恰得到目标父数加一。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r v w : Expr} {x p : ℕ} {a b : ℕ}

structure Pause (s t w : Expr) (x p : ℕ) : Prop extends ExactCopy s t x where
  pos : 0 < p
  old : p < len s
  fresh : len t < len w
  front : w.val.take (len t) = t.val
  parent : (code w).Child (p+1) (len t)
  low : Slot (code w) (p+1) (len t) (some G)

theorem Pause.before (g : Pause s t w x p) : Same (code w) (code t) (len t) := by
  have y : Dynamics.take w (len t) = t := Subtype.ext g.front
  exact (take_same _ _).symm.trans (by rw [←code_take,y];exact .refl _ _)

theorem Pause.under (g : Pause s t w x p) : Under (code t) (p+1) (len t) := by
  intro j l v
  obtain ⟨_,a⟩ := under_of_touch (code_order _) g.low.1 l v
  exact touch ((g.before v).mp a)

theorem Pause.source_under (g : Pause s t w x p) : Under (code s) p (len s) := by
  rw [g.left];exact under_source g.slide (by rw [←g.right];exact g.under)

theorem Pause.duplicate (g : Pause s t w x p) (f : v.val = s.val ++ [a])
    (m : col (code v) (len s) = col (code s) p)
    (z : r.val.take (len t) = t.val) (l : len r = len t+1)
    (u : (code v).Slide (code r) 0 1 (len s+1)) :
    r.val = t.val ++ [t.val[p+1]'g.parent.path.lt] := by
  have h := g.parent.path.lt
  have k := g.pos
  have q := g.old
  obtain ⟨b,y,d⟩ := under_copy g.under h
  have j : len t = len s+1 := by rw [g.right,g.left]
  have n : Same (code r) (code t) (len t) := by
    have e : Dynamics.take r (len t) = t := Subtype.ext z
    exact (take_same _ _).symm.trans (by rw [←code_take,e];exact .refl _ _)
  have e : Same (code v) (code s) (len s) := code_front f (tail':=[]) (List.append_nil _).symm
  have a : col (code r) (len t) = col (code t) (p+1) := by
    rw [j,u.exact (Nat.lt_succ_self _) (k.trans q),m,←e.colEq q,
      ←u.exact (Nat.lt_succ_of_lt q) k,n.colEq h]
  have b' : Same (code b) (code t) (len t) := code_front y (tail':=[]) (List.append_nil _).symm
  have z' := (n.trans b'.symm).forced ((code_n _).trans l)
    (by rw [code_n];unfold len;rw [y,List.length_append];rfl) (by rw [a,d];exact fun ⦃_ _⦄ _ => Iff.rfl)
  rwa [code_injective z']

theorem Pause.corrected (g : Pause s t w x p) :
    ∃ r v : Expr, r.val = s.val ++ [s.val[p]'g.old + 1] ∧ NoTwo r ∧ OpenRoot r v ∧
      v.val = t.val ++ [t.val[p+1]'g.parent.path.lt + 1] ∧
      (code r).Peak (len s) G p := by
  obtain ⟨r,y,k,a,d,e,h,f⟩ := bump g.source g.source_under g.pos g.old
  obtain ⟨v,⟨j,z⟩,_⟩ := open_exists k
  have l : len r = len s+1 := by unfold len;rw [y,List.length_append];rfl
  have idx : j = len s := Nat.succ.inj (z.left.symm.trans ((code_n _).trans l))
  subst j
  have n : len t = len s+1 := by rw [g.right,g.left]
  refine ⟨_,_,y,k,⟨_,z⟩,?_,h⟩
  have slide := (z.division (code_order _) (k.tall z.cut (by omega))).slide
  have front : Same (code r) (code s) (len s) := code_front y (tail':=[]) (List.append_nil _).symm
  have m : Same (code v) (code t) (len t) := by
    have b := g.toExactCopy.pre z
    rw [g.right]
    have eq := slide.source front.symm
    rw [g.left] at eq
    exact slide_same eq g.slide (Nat.zero_le _) b.symm
  have tv : v.val.take (len t) = t.val := by
    have eq : Dynamics.take v (len t) = t := code_injective (by
      rw [code_take];exact take_eq m (by rw [z.width];omega) (code_n _))
    exact congrArg Subtype.val eq
  obtain ⟨_,_,_,_,b,c,u⟩ := z.lower
  obtain ⟨rfl,rfl⟩ := h.unique b
  obtain ⟨v',n',a',d',e'⟩ := R5Global.last_peak ((code_n _).symm.trans z.width) c
  rw [f,a'] at u
  rw [←n,tv] at d' e'
  have q : len v' = len t+1 := by unfold len;rw [d',List.length_append];rfl
  have r' := g.duplicate d e (by rw [d'];exact List.take_left) q u
  have y' := (List.cons.inj (List.append_cancel_left (d'.symm.trans r'))).1
  rw [e',←y']
end R5Z.Letter
