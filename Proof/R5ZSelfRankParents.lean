import R5ZSelfRankGrid
/-! 任何正复制的原生父项都能从输出表反读周期。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSelfRank
open OmegaY.Normalization.Scale Machine Table OmegaY.Expansion OmegaY.Normalization.Low
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr next)
open R5ZSelfReadY (original)
open OmegaY.PTO (child rho)

variable {s t : Expr} {x n : ℕ}

theorem reverse_period {N : Mat} {m : ℕ} (w : len s = x+1) (l : x < m)
    (width : (code (next s n)).n = m) (v : Shows (code (next s n)) N m) :
    0 < x ∧ m = x + n * period N x ∧ ∀ j < m, x < j →
      same (predicted N (anchor N x) (period N x) j) (N j) j := by
  rcases split_last (code s) x with b|⟨h,y,p⟩
  · rw [blank_code w b,take_n] at width;omega
  obtain ⟨B,lenB,_,tiles,eq⟩ := actual w p n
  rw [eq,take_n,lenB,min_eq_left (Nat.le_succ _)] at width
  have r := p.left
  have u : Same (code (next s n)) B m := by rw [eq,←width];exact take_same _ _
  have cm : Same (code (next s n)) p.down (x+1) := (u.restrict l).trans tiles.start
  have q : anchor N x = y := up_index p (code_order _)
    (v.change (p.down_same.symm.trans (cm.symm.restrict (Nat.le_succ _))) l.le le_rfl)
    ((v l).change cm.symm (Nat.lt_succ_self _))
  rw [period,q]
  refine ⟨by omega,width.symm,?_⟩
  intro j b g
  have t : Shows B N m := v.change u.symm le_rfl le_rfl
  obtain _|k := n
  · simp [border] at width;omega
  have slide := tiles.period r (show 0 < 1 by decide) (show k+1 ≤ k+1 from le_rfl)
  rw [Nat.one_mul] at slide
  have z : j-(x-y) ≤ border x y k := by
    rw [border,Nat.succ_mul] at width;unfold border;omega
  have o := predicted_ok t (j:=j-(x-y)) (by omega) (show j = j-(x-y)+(x-y) by omega)
    (slide.restrict (Nat.succ_le_succ z)) (.refl _ _) b.le (by omega)
  exact (same_iff o (t b)).mpr ((agree_iff o (t b)).mpr ((Same.refl B m).match_col b _))

theorem no_shorter (e : (next s n).val = original) : 9 ≤ len s := by
  by_contra! b
  have y : next s n = src.val := Subtype.ext (e.trans left.symm)
  have l : (code (next s n)).n = 9 := by rw [code_n,len,e];rfl
  have k : 0 < len s := by
    by_contra! c
    have z : s.val = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero c)
    have t := OmegaY.Expansion.Dynamics.next_run s n
    rw [e,z] at t
    have : (List.nil : List ℕ) = original := Except.ok.inj
      ((OmegaY.Expansion.expand_delete_of_trivial (z ▸ s.property) n (.inl rfl)).symm.trans t)
    contradiction
  obtain ⟨m,f⟩ := Nat.exists_eq_succ_of_ne_zero k.ne'
  obtain ⟨p,q,r⟩ := reverse_period f (by omega : m < 9) l (y ▸ shown)
  rw [period,returning m p (by omega)] at q r
  apply reject m (List.mem_range.mpr (by omega)) p
  exact ⟨⟨n,by rw [Nat.mul_comm];omega⟩,fun j z => r j (List.mem_range.mp z)⟩

def stem := [1,3,10,11,2,5,15,24]
def up := stem ++ [52]

theorem unit_step {u : List ℕ} {k : ℕ} {N : Mat} (hs : s.val = u ++ [k+1])
    (ht : t.val = u ++ [k]) (kpos : 0 < k) (v : Shows (code t) N (u.length+1))
    (l : anchor N u.length + 1 = u.length) : next s 1 = t := by
  obtain ⟨h,y,p,d⟩ := lower_code hs (Nat.succ_lt_succ kpos) ht
  have a : anchor N u.length = y := up_index p (code_order _)
    ((show Shows p.down N (u.length+1) from d ▸ v).change p.down_same.symm (Nat.le_succ _) le_rfl)
    (by rw [d];exact v (Nat.lt_succ_self _))
  rw [a] at l
  obtain ⟨B,b,_,z,e⟩ := actual (s:=s) (x:=u.length) (by simp [len,hs]) p 1
  apply code_injective
  rw [e,show border u.length y 1 = u.length+1 by unfold border;omega,←d]
  exact ((take_same _ _).trans z.start).eq (by rw [take_n,b];unfold border;omega) p.down_n

theorem native_one (h : s.val = up) : next s 1 = src.val :=
  unit_step (u:=stem) (k:=51) h left (by decide) shown
    (by change anchor M 8 + 1 = 8;rw [returning 8 (by decide) (by decide)];rfl)

theorem minimal (size : len s ≤ 9) : (next s n).val = original ↔ s.val = up ∧ n = 1 := by
  refine ⟨fun e => ?_,?_⟩
  · have w := le_antisymm size (no_shorter e)
    have y : next s n = src.val := Subtype.ext (e.trans left.symm)
    have l : (code (next s n)).n = 9 := by rw [code_n,len,e];rfl
    obtain ⟨_,q,_⟩ := reverse_period (x:=8) w (by decide : 8 < 9) l (y ▸ shown)
    rw [period,returning 8 (by decide) (by decide),show a 8 = 7 from rfl] at q
    have d : n = 1 := by omega
    subst n
    obtain ⟨m,g⟩ := split_word (s:=s) (x:=8) w
    cases m with
    | zero =>
      have z := at_one g
      rw [List.length_take,show s.val.length = 9 from w,min_eq_left (by decide)] at z
      have r := blank_code w z 1
      rw [r,take_n] at l;omega
    | succ m =>
      have z : (s.val.take 8).length = 8 := by rw [List.length_take,show s.val.length = 9 from w];rfl
      have good := s.property
      rw [g] at good
      obtain ⟨p⟩ := OmegaY.Expansion.preparation_total (s.val.take 8).tail (m+1+1)
        (by
          obtain ⟨_,f,all⟩ := good.resolve_left (by simp)
          have a := congrArg List.tail f
          rw [List.tail_append_of_ne_nil (by intro h;rw [h] at z;contradiction)] at a
          intro j b
          apply all
          rw [List.tail_cons] at a
          rw [←a];exact List.mem_append_left _ b) (by omega)
      have fst : 1 :: (s.val.take 8).tail = s.val.take 8 := by
        obtain ⟨u,f,_⟩ := s.property.resolve_left (by intro j;rw [j] at z;contradiction)
        rw [f];rfl
      have run := OmegaY.Expansion.Dynamics.next_run s 1
      rw [g,e,←fst] at run
      have pre := p.decremented_prefix_of_expand (by omega) (by decide) run
      rw [fst,Nat.add_sub_cancel] at pre
      have eq := pre.eq_of_length (by rw [List.length_append,z];rfl)
      have front := congrArg (List.take 8) eq
      rw [List.take_append_of_le_length z.ge,List.take_take,min_self] at front
      change s.val.take 8 = stem at front
      rw [front] at eq g
      have f : m+1 = 51 := List.singleton_inj.mp (List.append_cancel_left
        (show stem ++ [m+1] = stem ++ [51] from eq))
      exact ⟨by rw [g,f];rfl,rfl⟩
  rintro ⟨h,rfl⟩;rw [native_one h,left]
end R5ZSelfRank
