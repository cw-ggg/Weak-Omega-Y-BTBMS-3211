import R5ZYFirstRelative
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYFirst
open R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

/-- 将原块插入前段后作直接像的复合映射。 -/
def spread (m : ℕ) := push 1 1 ∘ push 2 m

theorem spread_late (l : 2 ≤ i) : spread m i = push 2 (m+1) i := by
  simp only [spread,Function.comp_apply,push];split_ifs <;> omega

theorem spread_addr (h : Addr) (m : ℕ) : h.map (push 2 (m+1)) ≤ h.map (spread m) := by
  rw [← not_lt,Addr.lt_word,Addr.word_map,Addr.word_map]
  generalize h.word = z
  induction z with
  | nil => exact lt_irrefl _
  | cons a z ih =>
    rw [List.map_cons,List.map_cons,List.cons_lt_cons_iff]
    rintro (y|⟨_,y⟩)
    · rcases Prod.Lex.lt_iff.mp y with v|⟨_,v⟩
      · change spread m (OrderDual.ofDual (ofLex a).1) < push 2 (m+1) (OrderDual.ofDual (ofLex a).1) at v
        simp only [spread,Function.comp_apply,push] at v;split_ifs at v <;> omega
      exact lt_irrefl _ v
    exact ih y

theorem spread_far (f : A.Slide X 2 (m+1) (j+1)) (g : A.Span Y (spread m) (j+1))
    (l : 2 < j) (e : Same X Y (j+(m+1))) (b : i < j+(m+1)) (d : i ≠ 1) (z : i ≠ 2)
    (t : X h i (j+(m+1))) : Y h i (j+(m+1)) := by
  rw [←push_right l.le] at b e t ⊢
  obtain ⟨a,v,o⟩ := Span.push_range l b
  have q : spread m a = push 2 (m+1) a := by
    rcases lt_or_ge a 2 with k|k
    · have r := o.cap;rw [push_left k] at r
      have u : a = 0 := by
        by_contra! y
        have := o.low (by omega : 0 < a);rw [push_left (by decide : 0 < 2)] at this;omega
      rw [u];rfl
    exact spread_late k
  have og : Scale.Group (spread m) a i := by
    refine ⟨by rw [q];exact o.cap,?_⟩
    intro k u
    have p := o.low u
    rcases lt_or_ge k 2 with y|y
    · rw [push_left y] at p
      simp only [spread,Function.comp_apply,push];split_ifs <;> omega
    rw [spread_late y];exact p
  obtain ⟨u,r,s,t⟩ := f.back (Nat.lt_succ_self _) v o t
  rw [←spread_late l.le]
  apply (g.member (Nat.lt_succ_self _) v og).mpr
  rw [q]
  exact ⟨(Foot.same e (f.strict v)).mp u,_,s,t.trans (spread_addr _ _)⟩

theorem spread_one (a : Input t) (f : (code t).Slide X 2 (m+1) (j+1))
    (g : (code t).Span Y (spread m) (j+1)) (l : 2 < j)
    (e : Same X Y (j+(m+1))) (b : Slot Y 1 2 (some second)) (z : X h 1 (j+(m+1))) : Y h 1 (j+(m+1)) := by
  have v := (f.late (Nat.lt_succ_self _) l.le (by decide : 1 < 2)).mp z
  have u := slot_four a.strong a.first
  have bound₀ : h ≤ second := by
    by_contra! y
    obtain ⟨_,_,w,k,_⟩ := code_order t l Nat.one_lt_two v (fun r => y.not_ge (u.2 _ r));omega
  have q : Scale.Group (spread m) 1 1 := by
    refine ⟨by change 1 ≤ 2;decide,?_⟩
    intro k r;rw [show k = 0 by omega];exact Nat.one_pos
  rw [←push_right l.le,←spread_late l.le]
  apply (g.member (Nat.lt_succ_self _) (by omega : 1 < j) q).mpr
  have r := (spread_addr h m)
  exact ⟨.inr (lower b.1 ((e.loc (by omega : 1 < j+(m+1))).mp (loc z)) bound₀),
    _,v,(Failure.raised h _ _).trans r⟩

theorem spread_two (a : Input t) (f : (code t).Slide X 2 (m+1) (j+1))
    (g : (code t).Span Y (spread m) (j+1)) (l : 2 < j) (e : Same X Y (j+(m+1)))
    (b : Slot X 2 (2+(m+1)) (some third)) (z : X h 2 (j+(m+1))) : Y h 2 (j+(m+1)) := by
  have p : Scale.Group (push 2 (m+1)) 2 2 := by
    refine ⟨by rw [push_at];omega,?_⟩
    intro k r;rw [push_left r];exact r
  have z' := z
  rw [←push_right l.le] at z'
  obtain ⟨_,r,v,u⟩ := f.back (Nat.lt_succ_self _) l p z'
  have k := b.2 _ (f.middle (Nat.lt_succ_self _) l le_rfl (by omega) z')
  rw [←push_right l.le,←spread_late l.le]
  have q : Scale.Group (spread m) 1 2 := Scale.Group.last g.strict 1
  apply (g.member (Nat.lt_succ_self _) (by omega : 1 < j) q).mpr
  refine ⟨.inl ⟨rfl,(e.loc (by omega : 2 < j+(m+1))).mp (loc z)⟩,?_⟩
  have slot := slot_four a.strong a.first
  rcases (minG v).eq_or_lt with rfl|y
  · exact ⟨_,one_link a.strong.upper ((a.strong.pre (by decide : 1 < 2)).mpr (base_peak 0).bit)
      (by omega) (bound v),u⟩
  exact ⟨second,Table.trans slot.1 v (above_min a.strong.toThin v y),k⟩

theorem spread_le (a : Input t) (p : Prediction (code t) (code u) 2 (m+1))
    (g : (code t).Span (code v) (spread m) (len t)) (n : len v = len t+(m+1))
    (e : Same (code v) (code t) (2+(m+1)+1))
    (b : Slot (code t) 2 (2+(m+1)) (some third)) : u.val ≤ v.val := by
  have w := p.width;rw [code_n,code_n] at w
  rcases first_difference (code u) (code v) (len u) with r|⟨x,h,d,y⟩
  · exact le_of_eq (congrArg Subtype.val (code_injective (r.eq (code_n _) (by rw [code_n,w,n]))))
  rcases y with y|y
  · exact le_of_lt (show u.val < v.val from short_lex h (by omega) d y)
  have l : 2+(m+1) < x := by
    by_contra! z;exact y.2 ((e.trans p.pre.symm).match_col (Nat.lt_succ_of_le z) _)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : m+1 ≤ x)
  have r : 2 < j := by omega
  have f := p.slide.restrict (by rw [code_n];omega : j+1 ≤ (code t).n)
  have g' := g.restrict (by omega : j+1 ≤ len t)
  apply False.elim;apply y.not_ge
  intro i h l z no
  apply False.elim;apply no
  by_cases i₁ : i = 1
  · subst i;exact spread_one a f g' r d (changed_slot (e.symm.restrict (by omega)) (slot_four a.strong a.first)) z
  by_cases i₂ : i = 2
  · subst i;exact spread_two a f g' r d (changed_slot p.pre.symm b) z
  exact spread_far f g' r d l i₁ i₂ z

end R5ZYFirst
