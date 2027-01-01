import R5ZRaisedInsideYRows
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZRaisedInsideY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5ZRaisedY R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun R5ZRenameYFull R5ZTreeY R5ZRaiseGridY
open R5Z.Thin (Prediction prediction)
variable {s t u v : Expr} {r d j i x y m n b e k a l : ℕ} {f g : ℕ → ℕ}
variable {w z pre post tail : Word} {ds : Blocks} {book : Books}

theorem copy_peak (p : Prediction (code s) (code t) r d) (l : 2 ≤ r)
    (a : (code s).Peak i second 1) (k : r < i) : (code t).Peak (i+d) second 1 := by
  have v := (p.slide.restrict a.bound).peak (Single.push k d) a
  rwa [push_right k.le,push_left (by omega : 1 < r),show second.map (push r d) = second by
    unfold second Table.bare;simp [Addr.map,push_left (by omega : 1 < r)]] at v

theorem child_slide (h : Input s) (u₀ : Input u) (p : (code s).Peak (2+l) second 1)
    (eq : (u.val.drop 2).map (· + (num s.val (2+l)-4)) <+: s.val.drop (2+l)) :
    (code u).Slide (code s) 2 l (len u) := by
  obtain ⟨v,z,g⟩ := exact_image u₀ h p
  have a : v.val <+: s.val := by
    obtain ⟨r,y⟩ := eq
    refine ⟨r,?_⟩
    rw [g,List.append_assoc,y,List.take_append_drop]
  have v₀ : Same (code v) (code s) (len v) := by
    obtain ⟨r,y⟩ := a;exact code_front (front:=v.val) (tail:=[]) (List.append_nil _).symm y.symm
  have j := p.bound;rw [code_n] at j
  have w : len v = len u+l := by unfold len;rw [g,List.length_append,List.length_take,List.length_map,List.length_drop];unfold len at j;have := u₀.strong.wide;unfold len at this;omega
  exact z.target v₀ (by intro i q;unfold push;split <;> omega)

/-- 先把 4 块搬到差二头，再复合外层预测，所得仍是以 2 为根的单次位移。 -/
theorem child_copy (h : Input s) (p : Prediction (code s) (code t) r d) (l : 2 ≤ r)
    (k : r < i) (q : (code s).Peak i second 1) (c : (code s).Child b i)
    (w₀ : Double w) (eq : w.map (· + (num s.val b-2)) <+: s.val.drop i) :
    part t (i+d) (i+w.length+d) = w.map (· + (num t.val (push r d b)-2)) := by
  obtain ⟨u,e,_⟩ := R5ZRenameY.expr w₀
  have u₀ := input_raw e w₀
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (l.trans k.le)
  have f := bad_one h q c
  have E : u.val.drop 2 = w := by rw [e];rfl
  have v := child_slide h u₀ q (by rw [E,f,show num s.val b+2-4 = num s.val b-2 by omega];exact eq)
  have q' := copy_peak p l q k
  have t₀ := predict_input h p l
  have b' := copy_child p c k
  have f' := bad_one t₀ q' b'
  have B : 2 ≤ num t.val (push r d b) := by have := t₀.body (by omega : 2 < 2+j+d) (q'.bound.trans_eq (code_n _));omega
  have A : len u = 2+w.length := by simp [len,e,fullHead];omega
  have n := eq.length_le;rw [List.length_map,List.length_drop] at n
  have y := q.bound;rw [code_n,len] at y
  have length : 2+j+w.length ≤ len s := by unfold len;omega
  have z := p.width;rw [code_n,code_n] at z
  have g := v.join p.slide (by intro a u;rw [code_n];unfold push;split <;> omega)
  rw [show push r d ∘ push 2 j = push 2 (j+d) by funext i;unfold Function.comp push;split_ifs <;> omega] at g
  rw [Nat.add_assoc] at q'
  have M := (at_anchor u₀ t₀ q').2
  rw [part,List.drop_take]
  apply List.ext_getElem (by rw [List.length_take,List.length_drop,List.length_map];unfold len at *;omega)
  intro x _ m
  rw [List.length_map] at m
  rw [List.getElem_take,List.getElem_drop,List.getElem_map]
  have H : 2+j+d+x < len t := by omega
  rw [←val_num H]
  have U : 2+x < len u := by omega
  have N : num u.val (2+x) = w[x] := by
    have a := congrArg (fun v : Word => v[x]?) E
    rw [List.getElem?_drop,List.getElem?_eq_getElem U,List.getElem?_eq_getElem m] at a
    rw [val_num U];exact Option.some.inj a
  rcases Nat.eq_zero_or_pos x with rfl|a
  · rw [Nat.add_zero,u₀.four] at N;rw [Nat.add_zero,f'];omega
  have a' := digit (g.restrict U) u₀ M (by omega) U (by omega)
  rw [N,show 2+x+(j+d)=2+j+d+x by omega,←Nat.add_assoc] at a';omega

end R5ZRaisedInsideY
