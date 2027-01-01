import R5ZLetterExcise
import R5GlobalFactor

/-! 原生标准 ε 词的任意一枚数字 2 都切出同秩后段，故只能有一枚。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series Ordinal
open OmegaY.Expansion Dynamics
open scoped Ordinal
variable {s t : Expr} {j : ℕ}

theorem Epsilon.single (e : Epsilon s) : R5Global.Atom s.val := by
  apply (R5Global.atom_iff ⟨s,e.1⟩).mpr
  rw [← generated_rank]
  exact ⟨(opow_pos _ omega0_pos).trans_eq e.2, e.2 ▸ isPrincipal_add_omega0_opow _⟩

theorem Epsilon.wide (e : Epsilon s) : 1 < len s := by
  have z : 0 < len s := List.length_pos_iff.mpr e.single.1
  rcases (show 1 ≤ len s from z).eq_or_lt with r|r
  · have v : rank s = 1 := by
      rw [← code_rank,← wt_all,wt_blank (by rw [code_n,← r] : (code s).n = 0+1)
        le_rfl (fun _ b => Nat.not_lt_zero _ (lt b)),wt_empty (by rw [take_n];omega)]
      simp
    exact ((above_one e.2).ne v.symm).elim
  exact r

theorem two_peak (e : Epsilon s) (w : j < len s) (m : s.val[j] = 2) :
    (code s).Peak j G 0 := by
  have b : 0 < j := by
    by_contra! r
    obtain rfl : j = 0 := by omega
    obtain ⟨v,f⟩ := R5Global.first_one (s:=⟨s,e.1⟩) e.single.1
    change s.val = _ at f
    simp [f] at m
  let t := Dynamics.take s (j+1)
  let u := Dynamics.take s j
  have f : 0 < len u := by change 0 < (s.val.take j).length;rw [List.length_take,min_eq_left w.le];exact b
  have g : t.val = s.val.take j ++ [2] := by
    change s.val.take (j+1) = _
    rw [List.take_succ_eq_append_getElem w,m]
  have p₀ := lower_code (t:=snoc u f 0) (last:=2) g (by decide) rfl
  have l : (s.val.take j).length = j := List.length_take.trans (min_eq_left w.le)
  rw [l] at p₀
  obtain ⟨h,a,p,z⟩ := p₀
  have c : p.down.Blank j := by rw [z,←l];exact snoc_blank f
  have k : Same (code t) (code s) (j+1) := by
    unfold t;rw [code_take];exact take_same _ _
  rcases Nat.eq_zero_or_pos a with rfl|v
  · obtain rfl := zero_blank p c
    exact p.transport fun {_ _} => k (Nat.lt_succ_self _)
  have b' : (code s) G 0 a := R5Global.atom_link (s:=⟨s,e.1⟩) e.single v
    (by change a < (code s).n;rw [code_n];exact p.left.trans w)
  exact (c ((p.left_iff v).mpr ((k (Nat.lt_succ_of_lt p.left)).mpr b'))).elim

theorem two_attached (e : Epsilon s) (p : (code s).Peak j G 0) : Attached (code s) 0 j := by
  intro g i x a l k w
  refine ⟨fun t => ⟨(after_low (code_order _) p k a l t).1,
    Nat.eq_zero_of_le_zero (after_low (code_order _) p k a l t).2⟩,?_⟩
  rintro ⟨rfl,rfl⟩
  exact R5Global.atom_link (s:=⟨s,e.1⟩) e.single (p.left.trans_le k) w

theorem two_weight (e : Epsilon s) (p : (code s).Peak j G 0) : wt j (code s) = rank s := by
  have k := p.bound
  have b := wt_take (Nat.zero_le _) k
  have y := wt_power (cross_zero _ _) p.left (two_attached e p)
  rw [wt_all (code s),code_rank] at b y
  refine le_antisymm ((wt_bound _ _).trans_eq (code_rank _)) (le_of_not_gt fun z => ?_)
  exact (epsilon_mul e.2 b z).ne y.symm

theorem two_suffix (e : Epsilon s) (w : j < len s) (m : s.val[j] = 2) :
    ∃ t : Expr, t.val = 1 :: s.val.drop j ∧ Strong t ∧ Relative t ∧ normal t = s := by
  have p := two_peak e w m
  have b := p.left
  have v := p.bound
  have a := two_attached e p
  have f : Table.Free (code s) 1 (j-1) := by
    rw [Table.Free,Nat.add_sub_of_le b]
    intro g i y l t d z
    have := ((a (Nat.zero_le _) t d (bound z)).mp z).2;omega
  obtain ⟨B,u⟩ := f.omit (by omega)
  obtain ⟨t,rfl⟩ := (u.ordered (code_order s)).represent
  have r := u.width
  have z : t.val = 1 :: s.val.drop j := by
    have y := ins_digits u
    rw [Nat.add_sub_of_le b] at y
    have q : t.val.take 1 = [1] := single_word (s:=Dynamics.take t 1)
      (List.length_take.trans (min_eq_left (by change 1 ≤ len t;rw [← code_n];exact u.size)))
    exact (List.take_append_drop 1 t.val).symm.trans (by rw [q,←y];rfl)
  have k : Thin t := by
    refine ⟨⟨s.val.drop (j+1),by rw [z,List.drop_eq_getElem_cons w,m]⟩,?_⟩
    rw [z,List.tail_cons,← Nat.sub_add_cancel b,← List.drop_tail]
    exact fun t => e.single.2 (List.mem_of_mem_drop t)
  have t' := ins_local u (code_order s) (fun ⦃_ _ _⦄ _ b => (return_iff _).mpr e.1 b)
  have cj : Cross (code s) j 1 := fun ⦃_ _ _⦄ l d z =>
    ⟨((a (Nat.zero_le _) l d (bound z)).mp z).1,Nat.one_pos⟩
  have q : wt 1 (code t) = wt j (code s) := by
    refine le_antisymm (Maps.le (d:=1) (e:=j) ?_ cj (by omega) ?_) ?_
    · exact fun ⦃_ _ _⦄ l d y => ⟨(k.cross l d y).1,b⟩
    · intro g i y l d h
      have c : Cross (code t) 1 j := fun ⦃_ _ _⦄ l d y => ⟨(k.cross l d y).1,b⟩
      rw [mv_shift b l,mv_shift b (l.trans (lt h).le),mv_slide c h l b]
      exact u.slide.carry d h
    have g := slide_weight b k.cross cj r le_rfl u.slide
    rwa [take_long le_rfl] at g
  have y := k.power.trans (by rw [q,two_weight e p,e.2] : ω ^ wt 1 (code t) = rank s)
  exact ⟨t,z,thin_fixed k t' (by rw [y,e.2]),t',(normal_iff _ _).mpr ⟨e.1,y.symm⟩⟩
end R5Z.Letter
