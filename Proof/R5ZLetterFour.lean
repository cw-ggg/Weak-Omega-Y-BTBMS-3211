import R5ZLetterStrong

/-! 以 4 为锚的分列。数值上的全高首段使末列落在实际高子树内。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {A : Table} {s : Expr} {x j i : ℕ} {g : Addr}

abbrev second := bare 1 0

theorem gap : G < second := Addr.tip_left _ Nat.one_pos _ _

theorem four_last (w : len s = x+1) (v : (code s) G 0 1) (c : Cross (code s) 1 1)
    (p : (code s).Peak x second 1) (f : ∀ {h i}, 1 < i → ¬ (code s) h i x) :
    s.val = s.val.take x ++ [4] := by
  have b : p.down.Peak x G 1 := by
    refine ⟨p.edge_iff.mpr ⟨Loc.of_bit v,gap⟩,?_⟩
    intro h i z
    rcases lt_or_ge i 1 with l|l
    · exact ⟨(c l le_rfl ((p.left_iff l).mp z)).1.le,fun _ => l.le⟩
    obtain ⟨a,r⟩ := (p.right_iff l).mp z
    obtain rfl := l.eq_or_lt.resolve_right (fun t => f t a)
    rcases low_or_own c a with ⟨k,rfl⟩|rfl
    · exact (r.not_ge ((bare_mono _).monotone (Nat.zero_le _))).elim
    exact ⟨le_rfl,fun _ => le_rfl⟩
  have d := c.down p le_rfl
  have e := (p.down_same p.left).mpr v
  obtain ⟨t,m,k,r,y⟩ := R5Global.last_peak w p
  have a : len t = x+1 := by rw [← code_n,← k,p.down_n]
  rw [k] at b d e
  have eq := congrArg List.getLast? (r.symm.trans (peak_three a b e d))
  simp at eq
  rw [eq] at y;exact y

structure AllHigh (s : Expr) : Prop extends Strong s where
  strict : ∀ ⦃i⦄, 2 ≤ i → ∀ b : i < len s, 4 < s.val[i]

theorem AllHigh.tall (u : AllHigh s) (l : 1 < j) (w : j < len s) :
    TallAt (code s) 1 second j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases active_or (code s) 2 j with z|⟨g,i,b,r⟩
    case inr => exact (ih i (lt r) b ((lt r).trans w)).trans (.inr (touch r))
    by_contra h
    obtain ⟨g,i,b,k,m⟩ := u.upper l (w.trans_eq (code_n _).symm)
    obtain rfl := k.eq_or_lt.resolve_right (fun t => z t b)
    have t := m.resolve_left (lt_irrefl _)
    obtain ⟨n,rfl⟩ := (low_or_own u.cross b).resolve_right t.ne'
    have y : (code s).Peak j second 1 := by
      refine ⟨lower b (Loc.head _ _ _) ((bare_mono _).monotone (Nat.zero_le _)),?_⟩
      intro g i v
      rcases lt_or_ge i 1 with f|f
      · exact ⟨(u.cross f l.le v).1.le.trans gap.le,fun _ => f.le⟩
      obtain rfl := f.eq_or_lt.resolve_right (fun t => z t v)
      exact ⟨le_of_not_gt (fun q => h (.here v q)),fun _ => le_rfl⟩
    let t := Dynamics.take s (j+1)
    have a : len t = j+1 := List.length_take.trans (min_eq_left w)
    have v : (code t) G 0 1 := by
      unfold t;rw [code_take];exact take_bit.mpr ⟨by omega,(u.pre (by decide : 1 < 2)).mpr (base_peak 0).bit⟩
    have d := four_last a v (by unfold t;rw [code_take];exact u.cross.take _)
      (y.transport (by unfold t;rw [code_take];simp)) (by
        unfold t;rw [code_take];exact fun b r => z b (take_bit.mp r).2)
    change s.val.take (j+1) = (s.val.take (j+1)).take j ++ [4] at d
    rw [List.take_take,min_eq_left (Nat.le_succ j),List.take_succ_eq_append_getElem w] at d
    exact (u.strict l w).ne' (List.cons.inj (List.append_cancel_left d)).1

theorem above_four_last (w : len s = x+1) (c : Cross (code s) 1 1)
    (u : Upper (code s)) (v : (code s) G 0 1) (b : (code s) second 1 2)
    (k : (code s) g 2 x) : ∃ n, s.val = s.val.take x ++ [n+5] := by
  obtain ⟨h,a,p⟩ := (split_last _ _).resolve_left (fun f => f k)
  have l := c.active p (by decide : 1 ≤ 2) k
  have r := lt k
  have d : Upper p.down := by
    intro j i z
    rw [p.down_n] at z
    rcases (Nat.le_of_lt_succ z).eq_or_lt with rfl|f
    · rcases lt_trichotomy a 2 with t|rfl|t
      · exact ⟨_,_,(p.far_iff t).mpr k,by decide,.inl (by decide)⟩
      · exact ⟨_,_,(p.left_iff Nat.one_lt_two).mpr b,le_rfl,.inr gap⟩
      obtain ⟨_,_,m,y,e⟩ := u (by omega : 1 < a) (p.left.trans p.bound)
      exact ⟨_,_,(p.left_iff (lt m)).mpr m,y,e⟩
    obtain ⟨_,_,m,y,e⟩ := u i (f.trans p.bound)
    exact ⟨_,_,(p.down_same f).mpr m,y,e⟩
  have cv := c.down p l
  have e := (p.down_same (by omega : 1 < x)).mpr v
  obtain ⟨t,m,q,z,y⟩ := R5Global.last_peak w p
  have a : len t = x+1 := by rw [←code_n,←q,p.down_n]
  rw [q] at d cv e
  obtain ⟨n,f⟩ := high_last a (by omega) e cv d
  have eq := congrArg List.getLast? (z.symm.trans f)
  simp at eq
  exact ⟨n,by rw [eq] at y;exact y⟩
end R5Z.Letter
