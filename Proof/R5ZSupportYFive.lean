import R5ZSupportYGap
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}

structure Input (t : Expr) : Prop where
  strong : Strong t
  first : t.val.take 3 = [1,2,4]
  body : ∀ ⦃i⦄, 2 < i → i < len t → 4 < num t.val i

theorem Witness.input (g : Witness s t d) : Input t := by
  obtain ⟨w,z,k⟩ := g.block
  have a := g.width
  rw [z,List.length_cons] at a
  have f : ∀ ⦃i⦄, 2 < i → i < len t → 4 < num t.val i := by
    intro i l b;rw [val_num b]
    apply k
    have h : t.val.drop 3 = w := by rw [g.raw,z];rfl
    rw [←h];exact List.mem_drop_iff_getElem.mpr ⟨i-3,by change i-3+3 < len t;omega,by simp [Nat.add_sub_of_le l]⟩
  refine ⟨⟨g.thin,by omega,?_⟩,by rw [g.raw,z];rfl,f⟩
  intro i l w;rw [←val_num]
  rcases l.eq_or_lt with rfl|y
  · rw [g.raw,z];exact le_rfl
  exact (f y w).le

theorem Input.four (e : Input t) : num t.val 2 = 4 := by
  rw [←num_take _ (by decide : 2 < 3),e.first];rfl

theorem Input.five (e : Input t) (l : 2 < j) (w : j < len t) (h : num t.val j = 5) :
    (code t).Peak j G 2 :=
  weak_peak l w (fun i b k => e.four.trans_lt (e.body b (k.trans w))) (by rw [h,e.four]) e.strong.toThin (by decide)

theorem Input.no_mark (e : Input t) (l : 2 < j) (w : j < len t) (h : num t.val j = 5) :
    ∀ i, ¬Mark t j i := by
  have z := e.five l w h
  rintro i (⟨_,_,y⟩|⟨_,y,_⟩) <;> exact gap.not_ge (z.high y.1).1

theorem low_pre (p : (code s).Peak x second a) (g : Window s t r x)
    (b : num s.val x = 4) : p.down.Peak x G 1 := by
  obtain ⟨_,rfl⟩ := (four_peak g.source g.left b).unique p
  have k := g.cut
  have h := g.left
  have v : s.val = s.val.take x ++ [4] := by
    rw [←b,val_num (by omega : x < len s),←List.take_succ_eq_append_getElem,←h];exact List.take_length.symm
  have f := four_low g.source h v k p
  refine ⟨p.edge_iff.mpr ⟨base_loc g.source.toThin (by omega),gap⟩,?_⟩
  intro g' i e
  rcases lt_or_ge i 1 with t|t
  · exact ⟨(g.source.cross t le_rfl ((p.left_iff t).mp e)).1.le,fun _ => t.le⟩
  exact ⟨le_of_not_gt (fun y => f ⟨_,_,e,t,.inr y⟩),fun _ => le_of_not_gt (fun z => f ⟨_,_,e,t,.inl z⟩)⟩

theorem Window.gap_exists (g : Window s t r x) (h : Input t)
    (y : num t.val (x+1) ≠ 5 ∨ num s.val x ≠ 4) : ∃ a p u, Gap s t r u x a p := by
  obtain ⟨a,l,p⟩ := g.second_peak
  have z := g.cut
  obtain ⟨D,b⟩ := move_last ((g.slide.restrict (Nat.le_succ _)).source p.down_same) z
  obtain ⟨_,_,f,_,_⟩ := Figure.Affine.reduce g.left p
  obtain ⟨u,rfl⟩ := (b.ordered (by rw [←f];exact code_order _) (code_order _)).represent
  have e := b.pre.trans g.pre
  refine ⟨_,p,_,g,l,b.slide,e,?_⟩
  have v := g.source.high z (by rw [g.left];omega)
  rw [←val_num] at v
  rcases v.eq_or_lt with rfl'|v
  · have a := b.slide.peak (Single.push z 1) (low_pre p g rfl'.symm)
    rw [push_right z.le] at a
    have w := (code_n _).symm.trans b.width
    have i := h.body (i:=x+1) (Nat.succ_lt_succ z) g.fits
    have q := same_num e (by omega) g.fits.le (by omega : 2 < x+1)
    have d := low_digit w (show (code u).Peak (x+1) G 2 from a)
    have r := y.resolve_right (not_not.mpr rfl'.symm)
    exact num_cmp e (by omega) g.fits (by rw [d,q,h.four];omega)
  exact g.pred v p b.slide (code_order _) b.width e

theorem Window.five (g : Window s t r x) (h : Input t) (y : num t.val (x+1) = 5) : num s.val x = 4 := by
  by_contra w
  obtain ⟨_,_,_,k⟩ := g.gap_exists h (.inr w)
  exact h.no_mark (Nat.succ_lt_succ g.cut) g.fits y _ k.bad.1

theorem exact_not_five (e : Input t) (h : Strong s) (k : (code s).Slide (code t) 1 1 (x+1))
    (l : 1 < x) (w : x < len s) (b : x+1 < len t) : num t.val (x+1) ≠ 5 := by
  intro y
  have p := e.five (Nat.succ_lt_succ l) b y
  obtain ⟨_,i,v,z,u⟩ := h.upper l (w.trans_eq (code_n _).symm)
  have q := k.carry (Nat.lt_succ_self _) v
  rw [push_right z,push_right l.le] at q
  have d := ((p.high q).1).antisymm (minG q)
  rcases u with f|f
  · have := (p.high q).2 d;omega
  exact ((f.trans_le (Failure.raised _ _ _)).not_ge d.le)
end R5Z.Letter.SupportY
