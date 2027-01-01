import R5ZYZoneFactor
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

theorem early (h : Strong t) (l : 1 < j) (e : j < len t) (a : t.val[j] = 4)
    (u : 1+d < j) (v : j ≤ x+d) (f : (code t).Over 1 d x) : False := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ j)
  obtain ⟨_,b⟩ := four_at h l e a
  obtain ⟨g,k,y,z,_⟩ := h.upper (by omega : 1 < i) (by rw [code_n];omega)
  obtain ⟨X,s,w,q⟩ := f.failed
  have p := s.carry (by omega : i < x+1) y
  rw [push_right z,push_right (by omega : 1 ≤ i)] at p
  have t₀ : 1 < k+d := by have := f.width;omega
  rcases v.eq_or_lt with r|r
  · obtain rfl := Nat.add_right_cancel r
    obtain ⟨_,_,g,_,u,_⟩ := q.1 (lt p) p (b t₀)
    exact b (t₀.trans g) u
  exact b t₀ ((w r).mp p)

theorem new_return (h : Strong t) (l : 1 < j) (e : j < len t) (a : t.val[j] = 4)
    (z : j ≤ x) (f : (code t) second 1 x) : (code t).Return j x := by
  obtain ⟨p,g⟩ := four_at h l e a
  have k : (code t).Free 2 (j-2) := by
    apply four_free h _ (by rwa [Nat.add_sub_of_le l])
    simpa only [Nat.add_sub_of_le l] using a
  rw [Table.Free,Nat.add_sub_of_le l] at k
  intro b i y
  rcases lt_trichotomy i 1 with r|rfl|r
  · exact (h.attached (Nat.zero_le _) r l.le p.bound).trans
      (h.attached (Nat.zero_le _) r (l.le.trans z) (bound f)).symm
  · refine ⟨fun b => lower f (loc b) (p.high b).1,fun b => lower p.bit (loc b) ?_⟩
    rcases z.eq_or_lt with rfl|z
    · exact (p.high b).1
    by_contra! u
    obtain ⟨_,_,q,r,v,_⟩ := code_order t z l b (fun m => u.not_ge (p.high m).1)
    exact g q v
  exact iff_of_false (g r) (k r y z)

theorem later (h : Strong t) (l : 1 < j) (e : j < len t) (a : t.val[j] = 4)
    (v : Failure.Local (code t) j) (k : ∀ i, ¬ (code t).Over 1 (j-1) i)
    (y : (code t).Over 1 d x) (b : j < 1+d) : ¬ (code t) second 1 (1+d) := by
  intro z
  have eq : 1+(j-1) = j := by omega
  have r : (code t).Return j (j+(1+d-j)) := by
    rw [Nat.add_sub_of_le b.le];exact new_return h l e a b.le z
  apply R5Z.Thin.combine_return (d:=j-1) (L:=1+d-j) (j:=x) _ (by omega) (by omega) k (by rwa [eq])
    (by rw [eq];exact Failure.start (code_order _) r)
  rwa [show j-1+(1+d-j)=d by omega]

theorem higher (h : Strong t) (l : 1 < r) (y : (code t).Over r d i)
    (k : r < j) (v : j ≤ i+d) (b : j < len t) (a : t.val[j] = 4)
    (z : ∀ x, 1 < x → x < j → t.val.drop j ≤ t.val.drop x) (u : Failure.Local (code t) j) : False := by
  rcases le_or_gt (r+d) j with m|m
  · exact cut_safe h l y m v b a z
  have e := across_second h l y k m b a
  have f : ∀ i, ¬ (code t).Over r (j-r) i := by
    intro i y;have := y.start;exact cut_safe h l y (by omega) (by omega) b a z
  apply split_return (r:=r) (d:=j-r) (L:=r+d-j) (j:=i) _ (by omega) (by omega) f
  · rwa [Nat.add_sub_of_le k.le]
  · rw [Nat.add_sub_of_le k.le];apply Failure.start (code_order _);rw [Nat.add_sub_of_le m.le]
    exact new_return h (by omega) b a m.le e
  rwa [show j-r+(r+d-j)=d by omega]

theorem tail_order (tail : TailBound w (s.val.drop 2)) (eq : t.val = s.val ++ w) :
    ∀ x, 1 < x → x < len s → t.val.drop (len s) ≤ t.val.drop x := by
  intro x h l
  have v := tail (x-2);rw [List.drop_drop,Nat.add_sub_of_le h] at v
  rw [eq,List.drop_left,List.drop_append_of_le_length l.le];exact v

theorem attach_cover (k : Internal w) (u : BaseStrong s) (q : Relative s)
    (tail : TailBound w (s.val.drop 2)) (raw : t.val = 1 :: 2 :: w) (a : Covers t v) (g : best w v.val < s.val ++ w) :
    ∃ t : Expr, t.val = s.val ++ w ∧ Strong t ∧ Relative t := by
  have h₀ := k.1
  obtain ⟨l,e,m⟩ := high_base u
  have d₀ : ∀ i ∈ w, 4 ≤ i := by
    obtain ⟨_,rfl,h⟩ := h₀
    intro i y;rcases List.mem_cons.mp y with rfl|b
    · exact le_rfl
    exact (h i b).le
  have source := a.2.choose_spec.1.source
  obtain ⟨t,h,b⟩ := R5Z.Thin.head_of_high (l:=l ++ w) (fun i z => (List.mem_append.mp z).elim (m i) (d₀ i))
  have eq : t.val = s.val ++ w := by rw [h,e];rfl
  have wide : len s < len t := by obtain ⟨_,rfl,_⟩ := h₀;unfold len;rw [eq];simp
  have n := u.wide
  have v₀ := b.resolve_left (by intro y;rw [len,len,y] at wide;simp at wide;unfold len at n;omega)
  have four : t.val[len s] = 4 := by
    have l : t.val.drop (len s) = w := by rw [eq];exact List.drop_left
    obtain ⟨_,rfl,_⟩ := h₀;rw [List.drop_eq_getElem_cons wide] at l;exact (List.cons.inj l).1
  have bound := g.trans_eq eq.symm
  have prev : Dynamics.take t (len s) = s := Subtype.ext (by change t.val.take _ = _;rw [eq];exact List.take_left)
  have j := internal_safe k v₀ u eq
  have z : ∀ i, ¬ (code t).Over 1 (len s-1) i := by
    have low : v.val ≤ t.val := by rw [best_split source] at bound;exact (le_max_left _ _).trans bound.le
    have az := covers_safe a low (by unfold len at *;rw [raw,eq];simp;omega)
    rw [show len s-1 = 1+(len s-2) by omega]
    exact fun _ => uncross (offset v₀ h₀ u eq raw) az
  refine ⟨_,eq,v₀,?_⟩
  intro r d i l₀ y
  rcases lt_or_ge (i+d) (len s) with f|f
  · have k : Relative (Dynamics.take t (len s)) := prev.symm ▸ q
    unfold Relative at k;rw [code_take] at k
    exact k l₀ (y.change ((take_same _ _).restrict f))
  rcases lt_or_ge r (len s) with m|m
  case inr => exact j m y
  rcases l₀.eq_or_lt with rfl|r₀
  case inr => exact higher v₀ r₀ y m f wide four (tail_order tail eq) j
  rcases lt_trichotomy (1+d) (len s) with l|l|l
  · exact early v₀ n wide four l f y
  · rw [show d = len s-1 by omega] at y;exact z _ y
  have cl : Clear t (len s) := by
    intro i x r k m p
    have f : (code t).Free 2 (len s-2) := by
      apply four_free v₀ _ (by rwa [Nat.add_sub_of_le n]);simpa only [Nat.add_sub_of_le n] using four
    rw [Table.Free,Nat.add_sub_of_le n] at f
    obtain ⟨_,u⟩ := p;exact (f r k m u).elim
  have c := skip_clear v₀ cl n (fun k => gap.ne (k (four_at v₀ n wide four).1.bit).symm)
  have ys : Sweep (w.take 1) w.tail (SupportY.scan w) := (scan_iff h₀).mpr rfl
  refine sweep_safe (z:=s.val) v₀ ys ?_ n j ?_ ?_ ?_ (later v₀ n wide four j z y l) y
  · rw [eq,List.append_assoc,←List.drop_one,List.take_append_drop]
  · obtain ⟨_,rfl,_⟩ := h₀;rw [List.length_append];exact c
  · intro u f
    exact lt_of_le_of_lt ((fold_max ((SupportY.scan w).map material) v.val).2
      (.inr (List.mem_map_of_mem f))) bound
  rw [List.length_append];obtain ⟨_,rfl,_⟩ := h₀;exact l

theorem attach (p : Permitted w) (u : BaseStrong s) (q : Relative s)
    (tail : TailBound w (s.val.drop 2)) (a : AnchorY w v) (g : best w v.val < s.val ++ w) :
    ∃ t : Expr, t.val = s.val ++ w ∧ Strong t ∧ Relative t := by
  obtain ⟨_,_,_,r,m⟩ := permitted_data p a
  obtain ⟨_,b,z⟩ := p
  exact attach_cover (member_internal b z) u q tail r m.1 g

end R5ZYZone
