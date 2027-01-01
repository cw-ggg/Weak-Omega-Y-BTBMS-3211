import R5ZTreeYLocal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZTreeY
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

theorem plus_two (b : Input s) (k : 2 ≤ a) (l : a < x) (w : x < len s)
    (u : ∀ i, a < i → i < x → num s.val a < num s.val i)
    (vis : ∀ i, 2 ≤ i → (code s).Touch i x → (code s) second 1 i)
    (m : num s.val x = num s.val a + 2) : (code s).Peak x second 1 := by
  let t := Dynamics.take s (x+1)
  have r : len t = x+1 := List.length_take.trans (min_eq_left w)
  have c : Same (code t) (code s) (x+1) := by unfold t;rw [code_take];exact take_same _ _
  have f : ∀ i ≤ x, num t.val i = num s.val i := fun _ y => same_num c r.ge w (by omega)
  have b' : Input t := ⟨b.strong.take (by omega) w,by
    change (s.val.take _).take 3 = _;rw [List.take_take,min_eq_left (by omega),b.first],by
    intro j h z;rw [f _ (by omega)];exact b.body h (by omega)⟩
  exact (plus_two_last b' r k l (by intro i h y;rw [f _ l.le,f _ y.le];exact u _ h y)
    (fun _ h j => (c (Nat.lt_succ_of_lt j.lt)).mpr (vis _ h (j.change c.symm (Nat.lt_succ_self _))))
    (by rw [f _ le_rfl,f _ l.le,m])).transport (c (Nat.lt_succ_self _))

theorem at_anchor (b : Input s) (e : Input t) (p : (code t).Peak (2+L) second 1) :
    (code s).Anchor (code t) 2 L ∧ Middle (code t) L := by
  have c : Same (code t) (code s) 3 := by
    have eq : Dynamics.take t 3 = Dynamics.take s 3 := Subtype.ext (e.first.trans b.first.symm)
    have z : Same (code (Dynamics.take t 3)) (code (Dynamics.take s 3)) 3 := by rw [eq];exact .refl _ _
    rw [code_take,code_take] at z;exact (take_same _ _).symm.trans (z.trans (take_same _ _))
  refine ⟨⟨c.symm.restrict (by decide),?_,fun _ _ _ => ⟨c.colEq (by decide),.inr (.inl (code_order _))⟩⟩,?_⟩
  · intro g i z
    rcases lt_or_ge i 1 with u|u
    · exact (b.strong.attached (Nat.zero_le _) u (by decide) (by rw [code_n];exact b.strong.wide)).trans
        (e.strong.attached (Nat.zero_le _) u (by omega) p.bound).symm
    obtain rfl : i = 1 := by omega
    have r := slot_four b.strong b.first
    exact ⟨fun a => lower p.bit ((c.loc (by decide : 1 < 3)).mpr (loc a)) (r.2 _ a),fun a => lower r.1 ((c.loc (by decide : 1 < 3)).mp (loc a)) (p.high a).1⟩
  intro g i z y
  exact (minG y).eq_or_lt.resolve_right (fun l => (p.above y z).not_ge
    (above_min e.strong.toThin y l)) |>.symm

/-- 直接像的每个数字都只多出同一个偏移。 -/
theorem exact_image (b : Input s) (e : Input t) (p : (code t).Peak (2+L) second 1) :
    ∃ v : Expr, (code s).Slide (code v) 2 L (len s) ∧
      v.val = t.val.take (2+L) ++ (s.val.drop 2).map (· + (num t.val (2+L)-4)) := by
  obtain ⟨a,m⟩ := at_anchor b e p
  have w := b.strong.wide
  have j := p.bound;rw [code_n] at j
  obtain ⟨X,h,y,k,o⟩ := a.extend (by omega : 2 ≤ len s-1)
  obtain ⟨v,rfl⟩ := (o (code_order _) (code_order _)).represent
  rw [code_n] at h
  rw [Nat.sub_add_cancel (by omega : 1 ≤ len s)] at k
  have l : v.val.take (2+L) = t.val.take (2+L) := congrArg Subtype.val
    (show Dynamics.take v (2+L) = Dynamics.take t (2+L) from code_injective (by
      rw [code_take,code_take];exact (y.restrict (Nat.le_succ _)).cuts (by rw [code_n];omega) (by rw [code_n];omega)))
  have g := same_num y (by omega) j (Nat.lt_succ_self _)
  have t₀ := e.strong.high (by omega : 2 ≤ 2+L) j
  rw [←val_num] at t₀
  have mv : Middle (code v) L := fun ⦃_ _⦄ z q => m z ((y (Nat.lt_succ_self _)).mp q)
  refine ⟨v,k,?_⟩
  conv => lhs;rw [←List.take_append_drop (2+L) v.val,l]
  congr 1
  apply List.ext_getElem (by rw [List.length_map,List.length_drop,List.length_drop];unfold len at *;omega)
  intro i r _
  rw [List.getElem_drop,List.getElem_map,List.getElem_drop]
  have j' : 2+L+i < len v := by rw [List.length_drop] at r;unfold len;omega
  have i' : 2+i < len s := by omega
  rw [←val_num j',←val_num i']
  rcases Nat.eq_zero_or_pos i with rfl|t
  · rw [Nat.add_zero,Nat.add_zero,b.four];omega
  have z := digit (k.restrict i') b mv (by omega) i' (by omega)
  rw [show 2+i+L=2+L+i by omega] at z;omega

/-- 直接从母表的真实内部返回推出孩子许可和母块严格界。 -/
theorem child (e : Input t) (q : Failure.Local (code t) 2) (p : (code t).Peak (2+L) second 1)
    (d : Double c) (k : (c.map (· + (num t.val (2+L)-4))) <+: t.val.drop (2+L)) (l : 0 < L) :
    Internal c ∧ c < t.val.drop 2 := by
  obtain ⟨s,y,_⟩ := R5Z.Thin.head_of_high (l:=c) (by
    obtain ⟨_,rfl,b⟩ := d;exact List.forall_mem_cons.mpr ⟨le_rfl,fun i h => (b i h).le⟩)
  have b := input_raw y d
  obtain ⟨v,z,g⟩ := exact_image b e p
  have m := (at_anchor b e p).2
  have a : v.val <+: t.val := by
    obtain ⟨r,h⟩ := k
    refine ⟨r,?_⟩
    rw [g,y,List.drop_succ_cons,List.drop_succ_cons,List.drop_zero,List.append_assoc,h,List.take_append_drop]
  have t' : Same (code v) (code t) (len v) := by
    obtain ⟨r,h⟩ := a;exact code_front (front:=v.val) (tail:=[]) (List.append_nil _).symm h.symm
  have j := p.bound;rw [code_n] at j
  have w : len v = len s + L := by unfold len;rw [g,List.length_append,List.length_take,List.length_map,List.length_drop];unfold len at j;have := b.strong.wide;unfold len at this;omega
  have f : (code s).Slide (code t) 2 L (len s) := z.target t' (by intro i h;unfold push;split <;> omega)
  have u : ∀ x, 2 < x → x < (code s).n → (code s) G 2 x := by
    intro x j h;rw [code_n] at h
    obtain ⟨_,r⟩ := under_digits (s:=s) j h (by rw [b.four];exact fun _ z y => b.body z (y.trans_lt h))
    exact lower r (base_loc b.strong.toThin b.strong.wide) (minG r)
  have lt := less f l q ((at_anchor b e p).1.before.column (by
    have h : Dynamics.take s 3 = Dynamics.take t 3 := Subtype.ext (b.first.trans e.first.symm)
    have u : Same (code (Dynamics.take s 3)) (code (Dynamics.take t 3)) 3 := by rw [h];exact .refl _ _
    rw [code_take,code_take] at u
    exact (((take_same _ _).symm.trans (u.trans (take_same _ _))).match_col (by decide : 2 < 3) 2)))
    (w ▸ a.length_le : len s + L ≤ len t)
  refine ⟨⟨d,s,y,pull_local (by rw [code_n];exact f) (code_order _) (fun ⦃_ _ _⦄ i => q (by omega)) u m⟩,?_⟩
  obtain ⟨_,r⟩ := e.strong.start
  rw [y,r] at lt;rw [r];exact List.lex_cons_iff.mp (List.lex_cons_iff.mp lt)
end R5ZTreeY
