import R5ZYZoneSweep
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

theorem last_four (h : Strong t) (l : 1 < r) (y : (code t).Over r d i)
    (b : i+d < len t) (a : t.val[i+d] = 4) : False := by
  obtain ⟨p,k⟩ := four_at h (by have := y.start;omega) b a
  obtain ⟨X,m,e,v⟩ := y.failed
  have c : (code t) second 1 i := by
    obtain ⟨g,x,q,u,z⟩ := h.upper (l.trans y.start) (by rw [code_n];omega)
    rcases u.eq_or_lt with rfl|u
    · exact lower q (Loc.head _ _ _) (above_min h.toThin q (z.resolve_left (lt_irrefl _)))
    have n := m.carry (Nat.lt_succ_self _) q
    rw [push_right y.start.le] at n
    have t₀ : 1 < push r d x := u.trans_le (pushMono r d).le_apply
    obtain ⟨_,_,g,_,q,_⟩ := v.1 (lt n) n (k t₀)
    exact (k (t₀.trans g) q).elim
  obtain ⟨j,g,_,q,f,_⟩ := v.witness
  rcases lt_trichotomy j 1 with e|rfl|e
  · have w := h.attached (h:=g) (Nat.zero_le _) e (l.trans y.start).le
      (by rw [code_n];omega : i < (code t).n)
    exact f ((m.late (Nat.lt_succ_self _) y.start.le (e.trans l)).mpr
      (w.mpr ((h.attached (Nat.zero_le _) e (by have := y.start;omega) p.bound).mp q)))
  · exact f ((m.late (Nat.lt_succ_self _) y.start.le l).mpr (lower c (loc q) (p.high q).1))
  exact k e q

theorem cut_free (h : Strong t) (l : 1 < r) (y : (code t).Over r d i)
    (k : r ≤ x) (v : x < i) (b : x+d < len t) (a : t.val[x+d] = 4) :
    (code t).Free 2 (x-2) := by
  have z := (four_at h (by omega) b a).2
  have e : ∀ ⦃g j⦄, 1 < j → ¬ (code t) g j x := by
    intro g j u n
    have c := y.prior.carry v n;rw [push_right k] at c
    exact z (u.trans_le (pushMono r d).le_apply) c
  rw [Table.Free,Nat.add_sub_of_le (l.trans_le k : 2 ≤ x)]
  intro g u j c m n t'
  rcases n.eq_or_lt with rfl|n
  · exact e c t'
  obtain ⟨_,_,g,_,u,_⟩ := code_order t n m t' (e c)
  exact e (c.trans g.le) u

theorem omit_word (h : Strong t) (l : 1 < x) (b : x < len t) (v : (code t).Free 2 (x-2)) :
    ∃ s, (code s).Ins (code t) 2 (x-2) ∧ s.val = 1 :: 2 :: t.val.drop x := by
  obtain ⟨B,p⟩ := v.omit (by rw [code_n];omega)
  obtain ⟨s,rfl⟩ := (p.ordered (code_order _)).represent
  have e : Dynamics.take s 2 = (OmegaY.PTO.root 0).val := code_injective (by
    rw [code_take];exact take_eq (p.same.symm.trans h.pre) p.size (base_size 0))
  have q : s.val.take 2 = [1,2] := congrArg Subtype.val e
  have k := ins_digits p;rw [Nat.add_sub_of_le l] at k
  exact ⟨s,p,(List.take_append_drop 2 s.val).symm.trans (by rw [q,←k];rfl)⟩

theorem cut_less (h : Strong t) (l : 1 < r) (y : (code t).Over r d i)
    (k : r ≤ x) (v : x < i) (b : x+d < len t) (a : t.val[x+d] = 4) :
    t.val.drop x < t.val.drop (x+d) := by
  obtain ⟨s,z,g⟩ := omit_word h (by omega) (by omega) (cut_free h l y k v b a)
  have eq : 2+(x+d-2) = x+d := by omega
  have f := four_free h (x+d-2) (by omega) (by simpa only [eq] using a)
  obtain ⟨u,n,w⟩ := omit_word h (by omega) b f
  obtain ⟨X,m,e,q⟩ := y.failed
  let j := i-(x-2)
  have l' : 2 < j := by unfold j;omega
  have j₀ : j+(x-2) = i := by unfold j;omega
  have r₀ : push r d ∘ push 2 (x-2) = push 2 (x+d-2) := by
    funext y;simp only [Function.comp_apply,push];split_ifs <;> omega
  have p := (z.restricts (j+1)).join m (by intro k l;unfold push;split <;> omega)
  rw [r₀] at p
  rw [show i+d=j+(x+d-2) by omega] at e q
  obtain ⟨pre,a⟩ := Slide.reflect_lt p (n.restricts _) l' e q
  have end₀ := y.bound_end
  have g₀ := z.width;have u₀ := n.width
  rw [code_n,code_n] at g₀ u₀;rw [code_n] at end₀
  have t₀ : s.val < u.val := short_lex (by omega) (by omega) pre a
  rw [g,w] at t₀;exact List.lex_cons_iff.mp (List.lex_cons_iff.mp t₀)

theorem cut_safe (h : Strong t) (l : 1 < r) (y : (code t).Over r d i)
    (k : r+d ≤ j) (v : j ≤ i+d) (b : j < len t) (a : t.val[j] = 4)
    (z : ∀ x, 1 < x → x < j → t.val.drop j ≤ t.val.drop x) : False := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ j)
  rcases v.eq_or_lt with u|u
  · obtain rfl := Nat.add_right_cancel u;exact last_four h l y b a
  have := y.width
  exact (z x (by omega) (by omega)).not_gt (cut_less h l y (by omega) (by omega) b a)

end R5ZYZone
