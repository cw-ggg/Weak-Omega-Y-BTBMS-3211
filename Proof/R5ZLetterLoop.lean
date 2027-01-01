import R5ZLetterHalt

/-! primitive 的循环图。只读输入数字、底父及格最高标，逆搬后使用原生列解码。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r v w : Expr} {x p j i n m : ℕ}

def Output (w : Expr) (n : ℕ) (s r : Expr) :=
  (n = len w ∧ ((AboveB w (n-1) ∧ r = s) ∨ (¬ AboveB w (n-1) ∧ r.val = s.val ++ w.val.tail))) ∨
  (∃ a : n < len w, w.val[n] ≤ 4 ∧ r.val = s.val ++ w.val.tail) ∨
  (∃ a : n < len w, 4 < w.val[n] ∧ ∃ p, ∃ g : LowParent w n (p+1), ∃ h : p < len s,
    r.val = (s.val ++ [s.val[p]+1]) ++
      (if len w = n+1 ∧ w.val[n] = w.val[p+1]'(g.1.path.lt.trans a)+1
        then [] else w.val.tail))

def Loop (w r : Expr) := if len w = 2 then r = w else
  ∃ n s, Halt w n ∧ Segment w n s ∧ Output w n s r

theorem Output.unique (a : Output w n s t) (b : Output w n s r) : t = r := by
  rcases a with ⟨e,c⟩|⟨l,d,z⟩|⟨l,d,p,g,h,y⟩
  · obtain ⟨_,k⟩ := b.resolve_right (by rintro (⟨v,_⟩|⟨v,_⟩) <;> omega)
    rcases c with ⟨f,rfl⟩|⟨f,m⟩
    · exact (k.resolve_right (fun y => y.1 f)).2.symm
    exact Subtype.ext (m.trans (k.resolve_left (fun y => f y.1)).2.symm)
  · obtain ⟨_,_,u⟩ := (b.resolve_left (fun e => l.ne e.1)).resolve_right (fun ⟨_,v,_⟩ => v.not_ge d)
    exact Subtype.ext (z.trans u.symm)
  obtain ⟨_,_,j,k,_,u⟩ := (b.resolve_left (fun e => l.ne e.1)).resolve_left (fun ⟨_,v,_⟩ => d.not_ge v)
  obtain rfl := Nat.succ.inj (g.unique k)
  exact Subtype.ext (y.trans u.symm)

theorem Loop.unique (a : Loop w t) (b : Loop w r) : t = r := by
  unfold Loop at a b
  split at a <;> rename_i h
  · rw [if_pos h] at b;exact a.trans b.symm
  rw [if_neg h] at b
  obtain ⟨_,_,k,u,m⟩ := a
  obtain ⟨_,_,k',u',m'⟩ := b
  obtain rfl := k.unique k'
  obtain rfl := u.unique u'
  exact m.unique m'

theorem Fast.loop (u : Strong w) (f : Fast w r) : Loop w r := by
  have e := u.wide
  have h : w.val ≠ [1,2] := by intro z;unfold len at e;rw [z] at e;contradiction
  rw [Fast,if_neg h] at f
  rw [Loop,if_neg e.ne']
  rcases f with ⟨⟨a,y⟩,eq⟩|⟨s,x,g,k⟩|⟨s,t,x,a,g,z,b⟩|⟨s,t,x,p,g,k⟩
  · subst r
    let o : Expr := Dynamics.take w 1
    have z : o.val = [1] := by change w.val.take 1 = _;rw [y];rfl
    have c := congrArg (fun v => v[2]?) y
    rw [List.getElem?_eq_getElem e] at c
    have b : w.val[2] = 4 := Option.some.inj c
    exact ⟨2,o,⟨le_rfl,.inr ⟨e,.inl b.le⟩,fun _ l m => (m.not_ge l).elim⟩,
      by rw [Segment,if_pos rfl];exact z,.inr (.inl ⟨e,b.le,by rw [z,y];rfl⟩)⟩
  · have z : w.val.take (len w) = w.val := List.take_length
    refine ⟨_,_,g.halt z le_rfl (.inl rfl),g.segment z,.inl ⟨rfl,?_⟩⟩
    rw [show len w-1 = x+1 by rw [g.right];omega];exact k
  · have l : len t < len w := by unfold len;rw [z];simp
    have a' : w.val.take (len t) = t.val := by rw [z];exact List.take_left
    have v := congrArg (List.drop (len t)) z
    rw [List.drop_eq_getElem_cons l] at v
    conv at v => rhs;unfold len;rw [List.drop_left]
    have c := (List.cons.inj v).1.le
    exact ⟨_,_,g.halt a' l.le (.inr ⟨l,.inl c⟩),g.segment a',.inr (.inl ⟨l,c,b⟩)⟩
  have z : LowParent w (len t) (p+1) := ⟨g.parent,g.low⟩
  refine ⟨_,_,g.halt g.front g.fresh.le (.inr ⟨g.fresh,.inr ⟨_,z⟩⟩),g.segment g.front,
    .inr (.inr ⟨g.fresh,g.over_four,_,z,g.old,?_⟩)⟩
  have h := g.parent.path.lt
  have v := congrArg (fun v => v[p+1]?) g.front
  simp only [List.getElem?_take,if_pos h,List.getElem?_eq_getElem (h.trans g.fresh),List.getElem?_eq_getElem h] at v
  rw [Option.some.inj v];exact k
end R5Z.Letter
