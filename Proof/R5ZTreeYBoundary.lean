import R5ZTreeYOrdered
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

/-- 切口以后不再触及 4 和切口之间的任何旧位。 -/
def Closed (A : Table) (x : ℕ) := ∀ ⦃g i j⦄, 3 ≤ i → i < x → x ≤ j → ¬ A g i j

theorem closed (o : A.Ordered) (g : ∀ ⦃h i⦄, 3 ≤ i → ¬A h i x) : Closed A x := by
  intro h i j l k v u
  rcases v.eq_or_lt with rfl|v
  · exact g l u
  obtain ⟨_,_,b,_,y,_⟩ := o v k u (g l)
  exact g (l.trans b.le) y

theorem excise (l : 3 ≤ x) (b : x < len t) (v : Closed (code t) x) :
    ∃ s, (code s).Ins (code t) 3 (x-3) ∧ s.val = t.val.take 3 ++ t.val.drop x := by
  have f : (code t).Free 3 (x-3) := by rw [Table.Free,Nat.add_sub_of_le l];exact v
  obtain ⟨B,p⟩ := f.omit (by rw [code_n];omega)
  obtain ⟨s,rfl⟩ := (p.ordered (code_order _)).represent
  have e : Dynamics.take s 3 = Dynamics.take t 3 := code_injective (by
    rw [code_take,code_take];exact p.same.symm.cuts p.size (by rw [code_n];omega))
  have q : s.val.take 3 = t.val.take 3 := congrArg Subtype.val e
  have k := ins_digits p;rw [Nat.add_sub_of_le l] at k
  exact ⟨s,p,(List.take_append_drop 3 s.val).symm.trans (by rw [q,←k])⟩

theorem short_three (m : A.Slide X 3 d 4) (n : B.Slide Y 3 d 4)
    (z : X.Short (3+d) Y (3+d) (3+d)) (f : Closed Y (3+d)) : A.Short 3 B 3 3 := by
  constructor
  · intro r h k u v
    obtain ⟨i,g,l,a,b,c⟩ := z.1 (by omega : r < 3+d)
      ((m.late (by decide) le_rfl k).mpr u) (fun w => v ((n.late (by decide) le_rfl k).mp w))
    have j : i < 3 := lt_of_not_ge fun r => f r a le_rfl b
    exact ⟨i,g,l,j,(n.late (by decide) le_rfl j).mp b,fun w => c ((m.late (by decide) le_rfl j).mpr w)⟩
  intro e
  obtain ⟨i,g,k,b,c,_⟩ := z.witness
  have j : i < 3 := lt_of_not_ge fun r => f r k le_rfl b
  exact c ((m.late (by decide) le_rfl j).mpr ((e j).mpr ((n.late (by decide) le_rfl j).mp b)))

theorem smaller (l : 3 ≤ r) (y : (code t).Over r d i) (k : r ≤ x) (v : x ≤ i)
    (b : x+d < len t) (f : Closed (code t) (x+d)) : t.val.drop x < t.val.drop (x+d) := by
  obtain ⟨X,m,e,q⟩ := y.failed
  have earlier : Closed (code t) x := by
    apply closed (code_order _)
    intro h j z u
    have c := m.carry (Nat.lt_succ_of_le v) u
    rw [push_right k] at c
    have z' := z.trans ((pushMono r d).le_apply (x:=j))
    rcases v.eq_or_lt with rfl|v
    · obtain ⟨_,_,u₀,b₀,a,_⟩ := q.1 (lt c) c (f z' (lt c) le_rfl)
      exact f (z'.trans u₀.le) b₀ le_rfl a
    exact f z' (lt c) le_rfl ((e (by omega : x+d < i+d)).mp c)
  obtain ⟨s,z,g⟩ := excise (l.trans k) (by omega) earlier
  obtain ⟨u,n,w⟩ := excise (by omega) b f
  let j := i-(x-3)
  have l' : 3 ≤ j := by unfold j;omega
  have j₀ : j+(x-3) = i := by unfold j;omega
  have r₀ : push r d ∘ push 3 (x-3) = push 3 (x+d-3) := by
    funext y;simp only [Function.comp_apply,push];split_ifs <;> omega
  have p := (z.restricts (j+1)).join m (by intro k l;unfold push;split <;> omega)
  rw [r₀] at p
  rw [show i+d=j+(x+d-3) by omega] at e q
  have h : Same (code s) (code u) j ∧ (code s).Short j (code u) j j := by
    rcases l'.eq_or_lt with t₀|t₀
    · rw [← t₀] at p q ⊢
      exact ⟨z.same.symm.trans n.same,short_three p (n.restricts _) q (by rw [Nat.add_sub_of_le (by omega : 3 ≤ x+d)];exact f)⟩
    exact Slide.reflect_lt p (n.restricts _) t₀ e q
  have end₀ := y.bound_end
  have g₀ := z.width;have u₀ := n.width
  rw [code_n,code_n] at g₀ u₀;rw [code_n] at end₀
  have t₀ : s.val < u.val := short_lex (by omega) (by omega) h.1 h.2
  rwa [g,w,R5Z.Thin.lex_left] at t₀

end R5ZTreeY
