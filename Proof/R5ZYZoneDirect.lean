import R5ZYZoneTail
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

theorem covers_safe (a : Covers t s) (l : s.val ≤ v.val) (b : len t ≤ len v+1) :
    Safe (code v) (code t) 1 := by
  obtain ⟨w,r,p,y⟩ := a
  have width := p.width
  intro i k X f e z
  obtain ⟨_,_,_,bit,_⟩ := z.witness
  have n := bound bit;rw [code_n] at n
  have st := (e.restrict (by omega : 3 ≤ i+1)).trans p.start.symm
  rcases first_difference X (code r) (min (i+1) (len r)) with m|⟨j,h,g,d⟩
  · rcases le_or_gt (len r) (i+1) with u|u
    · rw [min_eq_right u] at m
      exact y.not_gt (prefix_strict (word_prefix (m.symm.trans (e.restrict u)) (by omega)) (by change len r < len t;omega))
    rw [min_eq_left u.le] at m
    rcases m.tri with a|a|a
    · obtain ⟨c,d⟩ := Slide.reflect_lt f (p.slide.restrict (by omega)) k m a
      exact l.not_gt (short_lex (by omega) (by omega) c d)
    · exact y.not_gt (short_lex (by omega) (by omega) (m.symm.trans e) (a.symm.dom.trans_earlier z))
    exact y.not_gt (short_lex (by omega) (by omega) (m.symm.trans e) (a.trans z))
  have j₀ : 3 ≤ j := le_of_not_gt fun t₀ => d.elim (fun h => h.2 (st.match_col t₀ _))
    (fun h => h.2 (st.symm.match_col t₀ _))
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rcases d with d|d
  · obtain ⟨c,m⟩ := Slide.reflect_lt (f.restrict (by omega)) (p.slide.restrict (by omega)) (by omega) g d
    exact l.not_gt (short_lex (by omega) (by omega) c m)
  exact y.not_gt (short_lex (by omega) (by omega) (g.symm.trans (e.restrict (by omega)))
    (d.trans_dom (e.match_col (by omega : x+1 < i+1) _).dom))
theorem uncross (p : B.Ins A 2 m) (h : Safe A B 1) (z : A.Over 1 (1+m) i) : False := by
  have k := z.start
  obtain ⟨X,f,e,b⟩ := z.failed
  have c : push 2 m ∘ push 1 1 = push 1 (1+m) := by
    funext j;simp only [Function.comp_apply,push];split_ifs <;> omega
  have y : Span A X (push 2 m ∘ push 1 1) (i+1) := by rw [c];exact f
  have u : Span A A (push 2 m ∘ push 1 1) i := by rw [c];exact z.prior
  have v := (p.restricts (i+1)).cancel_right u (by intro j l;unfold push;split <;> omega)
  obtain ⟨C,q⟩ := move_last v k
  have r : Span C X (push 2 m) (push 1 1 i) := by
    rw [push_right k.le]
    apply ((p.restricts (i+1)).source q.pre).target e.symm
    intro j l;unfold push;split <;> omega
  have d := q.slide.cancel_point y r (Single.push k 1) (by rw [push_right k.le];exact Single.push (by omega) _)
  rw [push_right k.le] at d
  rw [←Nat.add_assoc] at e b
  exact h k q.slide q.pre (Slide.reflect_lt d (p.restricts _) (by omega) e b).2

theorem offset (h : Strong t) (p : Double w) (a : BaseStrong s) (eq : t.val = s.val ++ w)
    (y : u.val = 1 :: 2 :: w) : (code u).Ins (code t) 2 (len s-2) := by
  have b := a.wide
  have k : t.val.drop (2+(len s-2)) = w := by rw [Nat.add_sub_of_le b,eq];exact List.drop_left
  have n : 2+(len s-2) < len t := by
    obtain ⟨_,rfl,_⟩ := p;rw [Nat.add_sub_of_le b];unfold len;rw [eq];simp
  have f : t.val[2+(len s-2)] = 4 := by
    obtain ⟨_,rfl,_⟩ := p;rw [List.drop_eq_getElem_cons n] at k;exact (List.cons.inj k).1
  obtain ⟨B,o⟩ := (four_free h _ n f).omit (by rw [code_n];exact n.le)
  obtain ⟨v,rfl⟩ := (o.ordered (code_order _)).represent
  have start : Dynamics.take v 2 = (OmegaY.PTO.root 0).val := code_injective (by
    rw [code_take];exact take_eq (o.same.symm.trans h.pre) o.size (base_size 0))
  have e : u = v := Subtype.ext (by
    conv => rhs;rw [←List.take_append_drop 2 v.val,←ins_digits o,k,show v.val.take 2 = [1,2] from congrArg Subtype.val start]
    exact y)
  rwa [e]

theorem direct_root (p : Permitted w) (h : Strong t) (b : BaseStrong s)
    (eq : t.val = s.val ++ w) (a : AnchorY w v) (l : v.val ≤ t.val) :
    ∀ i, ¬ (code t).Over 1 (len s-1) i := by
  obtain ⟨y,_,u,f,g⟩ := permitted_data p a
  have n := b.wide
  have z := covers_safe g.1 l (by rw [len,len,eq,f];simp;unfold len at n;omega)
  rw [show len s-1 = 1+(len s-2) by omega]
  exact fun _ => uncross (offset h y b eq f) z

theorem internal_safe (k : Internal w) (h : Strong t) (b : BaseStrong s)
    (eq : t.val = s.val ++ w) : Failure.Local (code t) (len s) := by
  obtain ⟨y,u,f,g⟩ := k
  have p := offset h y b eq f
  have n := (input_raw f y).strong.wide
  obtain ⟨x,r⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : len u ≠ 0)
  have k := g.copy (p.restricts (x+1)) (by rw [p.width,code_n,r];omega)
  rwa [Nat.add_sub_of_le b.wide] at k

end R5ZYZone
