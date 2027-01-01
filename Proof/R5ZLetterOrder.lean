import R5GlobalWeak
import ScaleGreatest
import R5ZStar

/-! §3.1 只删位置零的返回。相对可达性在原始整数词上成立。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open R5Z.Failure (Local)
variable {s t : Expr} {F : Table} {m r : ℕ} {h : Addr}

structure Thin (s : Expr) : Prop where
  start : ∃ u, s.val = 1 :: 2 :: u
  tail : 1 ∉ s.val.tail

structure Strong (s : Expr) : Prop extends Thin s where
  wide : 2 < len s
  high : ∀ ⦃i⦄, 2 ≤ i → ∀ b : i < len s, 4 ≤ s.val[i]

def Relative (s : Expr) := Local (code s) 1

theorem generated_relative (g : Generated s) : Relative s :=
  fun ⦃_ _ _⦄ _ v => (return_iff _).mpr g v

theorem relative_iff (s : Expr) : Generated s ↔ Relative s ∧ ∀ d j, ¬(code s).Over 0 d j := by
  rw [← return_iff]
  refine ⟨fun h => ⟨fun ⦃_ _ _⦄ _ v => h v, fun _ _ v => h v⟩,?_⟩
  rintro ⟨h,b⟩ r d j v
  rcases Nat.eq_zero_or_pos r with rfl|l
  · exact b d j v
  exact h l v

theorem Thin.pre (u : Thin s) : (code s).Same (base 0) 2 := by
  obtain ⟨w,e⟩ := u.start
  exact code_front (front:=[1,2]) (tail:=w) (tail':=[]) e rfl

theorem Thin.link (u : Thin s) : Linked (code s) 0 (code s).n := by
  apply R5Global.zero_link
  intro i hi w z
  rw [code_n] at w
  let v := Dynamics.take s (i+1)
  have r : (code v).Blank i := by
    unfold v
    rw [code_take]
    exact fun ⦃_ _⦄ t => z (take_bit.mp t).2
  have f : len v = i+1 := List.length_take.trans (min_eq_left w)
  have t : 1 ∈ v.val.tail := by
    have k : 0 < (v.val.take i).length := by rw [List.length_take]; unfold len at f;omega
    rw [R5Global.last_blank f r]
    cases y : v.val.take i with
    | nil => rw [y] at k;contradiction
    | cons => simp
  change 1 ∈ (s.val.take (i+1)).tail at t
  apply u.tail
  obtain ⟨a,e⟩ := u.start
  rw [e,List.take_succ_cons,List.tail_cons] at t
  rw [e,List.tail_cons]
  exact List.mem_of_mem_take t

theorem Thin.attached (u : Thin s) : Attached (code s) 0 1 := by
  intro g i j _ a b c
  obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a)
  have f : ∀ {k}, (code s) k 0 1 → k = G := fun z =>
    ((base_peak 0).high ((u.pre (by decide : 1 < 2)).mp z)).1.antisymm (minG z)
  refine ⟨fun z => ⟨?_,rfl⟩,?_⟩
  · rcases b.eq_or_lt with rfl|l
    · exact f z
    apply f
    by_contra e
    obtain ⟨_,_,p,q,_⟩ := code_order s l (by decide : 0 < 1) z e
    omega
  rintro ⟨rfl,_⟩
  exact u.link b c

theorem Thin.control (u : Thin s) (v : Rise (code s) F m h r) (b : 2 ≤ m) : 1 ≤ r := by
  by_contra! k
  obtain rfl : r = 0 := by omega
  have f : ∀ {i g}, 0 ≤ i → i < 1 → (code s) g i 1 → (code s) g i m := by
    intro i g a t z
    obtain ⟨rfl,rfl⟩ := (u.attached a t le_rfl (bound z)).mp z
    exact u.link (by omega) v.bound_col
  have q : Rise (code s) F (0+m) h 0 := by rwa [Nat.zero_add]
  exact q.peak.no_cross q.ordered q.same.symm Nat.one_pos (by omega)
    (by simpa only [Nat.zero_add] using @f)

theorem Thin.reached (u : Thin s) (q : Relative s) (b : 2 ≤ m)
    (v : Rise (code s) F m h r) : Comes (code s) F := by
  by_contra e
  obtain ⟨i,a,j,w,⟨d,k,_,_,bad⟩,_,_,p⟩ := v.failure (code_order _) e
  exact q (u.control p (b.trans w)) bad

/-- 仅小端要求相对许可。大端可为任意以 1,2 起首的合法原始词。 -/
theorem path_iff (u : Thin s) (q : Relative s) (v : ∃ w, t.val = 1 :: 2 :: w) :
    Dynamics.Path t s ↔ ¬ Dynamics.Lex t s := by
  refine ⟨not_lt_of_path,fun l => ?_⟩
  rcases Table.first_difference (code s) (code t) (min (len s) (len t)) with a|⟨j,hj,c,b⟩
  · rcases Nat.le_total (len s) (len t) with h|h
    · rw [min_eq_left h] at a
      have eq : Dynamics.take t (len s) = s := code_injective (by
        rw [code_take]; exact Table.take_eq a.symm (by simpa) (code_n s))
      exact eq ▸ path_take _ _
    rw [min_eq_right h] at a
    have eq : Dynamics.take s (len t) = t := code_injective (by
      rw [code_take];exact Table.take_eq a (by simpa) (code_n t))
    have r : Dynamics.Path s t := eq ▸ path_take s (len t)
    rcases lex_trichotomy t s with e|e|e
    · exact (l e).elim
    · rw [e];exact .refl _
    exact (not_lt_of_path r e).elim
  obtain ⟨vs,vt⟩ := lt_min_iff.mp hj
  rcases b with b|b
  case inr => exact (l (short_lex vt vs c.symm b)).elim
  have mj : 2 ≤ j := by
    by_contra! e
    obtain ⟨w,f⟩ := v
    have a : (code t).Same (base 0) 2 := code_front (front:=[1,2]) (tail:=w) (tail':=[]) f rfl
    exact b.2 ((u.pre.trans a.symm).match_col e _)
  obtain ⟨H,P,y,p⟩ := (code_order s).rise (by omega : 0 < j) (by simpa)
  have c' := (Table.take_same (code t) (j+1)).restrict (Nat.le_succ _)
  have a := p.below (c'.trans c.symm) (Table.Short.change_right b (Table.take_same _ _))
    ((code_order t).take _) (Nat.min_eq_left (by rw [code_n]; exact vt))
  have z := (u.reached q mj p).trans a
  rw [← code_take] at z
  exact (path_take t _).trans (path_of_comes z)

theorem rank_lt (u : Thin s) (q : Relative s) (v : ∃ w, t.val = 1 :: 2 :: w)
    (l : Dynamics.Lex s t) : rank s < rank t := by
  have p := (path_iff u q v).mpr (lex_asymm l)
  exact OmegaY.Normalization.desc_lt (p.eq_or_desc.resolve_left
    (fun e => by subst t; exact lex_asymm l l))

theorem rank_iff (u : Thin s) (q : Relative s) (v : Thin t) (p : Relative t) :
    rank s < rank t ↔ Dynamics.Lex s t := by
  refine ⟨fun h => ?_,rank_lt u q v.start⟩
  rcases lex_trichotomy s t with a|rfl|a
  · exact a
  · exact (lt_irrefl _ h).elim
  exact (h.asymm (rank_lt v p u.start a)).elim

theorem normal_order (u : Thin s) (q : Relative s) (v : Thin t) (p : Relative t) :
    Dynamics.Lex (normal s) (normal t) ↔ Dynamics.Lex s t :=
  (OmegaY.Normalization.lt_iff _ _).trans (rank_iff u q v p)

theorem unique (u : Thin s) (q : Relative s) (v : Thin t) (p : Relative t)
    (e : rank s = rank t) : s = t := by
  rcases lex_trichotomy s t with a|a|a
  · exact ((rank_lt u q v.start a).ne e).elim
  · exact a
  exact ((rank_lt v p u.start a).ne e.symm).elim
end R5Z.Letter
