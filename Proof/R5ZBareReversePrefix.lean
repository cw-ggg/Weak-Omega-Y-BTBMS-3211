import R5ZBareReverseObstruction
/-! 实际生成词的两种可能前缀。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZBareReverse
open R5ZFullPairRank.Copy (series w t numbers)
open R5ZYLiftPosition (point)
open OneY.Normalization OneY.Numeric
open R5TriProbe (R)
open R5WReselectReview (Cut)
variable {n : ℕ} {s : ZeroY.Expr}

theorem convex {a b c : List ℕ} (l : a ≤ b) (h : b < c) (p : a <+: c) : a <+: b := by
  obtain ⟨d,rfl⟩ := p
  induction a generalizing b with
  | nil => exact List.nil_prefix
  | cons x a ih =>
    cases b with
    | nil => exact (l.not_gt (List.nil_lt_cons ..)).elim
    | cons y b =>
      rcases R5ZHZYBare.head_le l with t|⟨rfl,u⟩
      · rcases List.cons_lt_cons_iff.mp h with r|⟨r,_⟩
        · exact (t.not_gt r).elim
        exact (t.ne r.symm).elim
      obtain ⟨v,rfl⟩ := ih u (List.cons_lt_cons_self.mp h)
      exact ⟨v,rfl⟩

theorem denum {a b : ZeroY.Expr} (g : Generated a) (f : Generated b) (h : rank a < rank b) :
    a.values < b.values := by
  have l : ZeroY.SeqLt a.values b.values := (generated_rank_lt g f).mp h
  generalize a.values = x, b.values = y at l ⊢
  induction l with
  | nil => exact List.nil_lt_cons ..
  | head v => exact List.Lex.rel v
  | tail _ _ ih => exact List.Lex.cons ih

theorem gen_nine : Generated (w false) := by
  have h : w false = (R5ZYLiftPosition.one 2).val := ZeroY.Expr.ext R5ZYLiftPosition.second.1.symm
  rw [h];exact (R5ZYLiftPosition.one 2).property

theorem gen_branch (n : ℕ) : Generated (t false n) := path_generated gen_nine (.single _ n)

theorem good_prefix (g : Generated s)
    (l : OmegaY.PTO.rho (R5ZFullPairRank.y false n) < rank s)
    (h : rank s < OmegaY.PTO.rho (point false)) :
    series false n <+: s.values ∧ series false n ≠ s.values := by
  have m := R5ZFullPairRank.steps false
  rw [←m.2] at h
  obtain ⟨j,p⟩ := Ordinal.lt_iSup_iff.mp h
  have lt := m.1.lt_iff_lt.mp (l.trans p)
  rw [←R5ZHZYBare.calibrated] at p l
  have lo := denum (gen_branch n) g l
  have hi := denum g (gen_branch j) p
  rw [numbers] at lo hi
  refine ⟨convex lo.le hi ?_,lo.ne⟩
  exact List.IsPrefix.map _ (List.prefix_iff_eq_take.mpr (by
    rw [List.length_range,List.take_range,Nat.min_eq_left (by omega : n+2 ≤ j+2)]))

theorem bad_prefix (g : Generated s) (l : OmegaY.PTO.rho (point false) ≤ rank s)
    (h : rank s < rank (ZeroY.Expr.seed 3)) : [1,3,9] <+: s.values := by
  have m : s.values < [1,4] := denum g ⟨3,.refl _⟩ h
  have b : s.values < [1,3,10] := lt_of_not_ge (fun a => R5ZYLiftPosition.gap a m g)
  have f : [1,3,9] ≤ s.values := by
    rw [←nine_rank,OneY.Normalization.Table.code_rank] at l
    exact le_of_not_gt fun u => l.not_gt ((generated_rank_lt g gen_nine).mpr (R5ZYLiftPosition.to_one u))
  cases e : s.values with
  | nil => rw [e] at f;exact (f.not_gt (List.nil_lt_cons ..)).elim
  | cons a z =>
    rw [e] at f b
    have ex : a = 1 := by
      have := R5ZHZYBare.head_le f
      have := List.cons_lt_cons_iff.mp b
      omega
    subst a
    rw [List.cons_lt_cons_self] at b
    rw [←not_lt,List.cons_lt_cons_self,not_lt] at f
    cases z with
    | nil => exact (f.not_gt (List.nil_lt_cons ..)).elim
    | cons a z =>
      have ex : a = 3 := by
        have := R5ZHZYBare.head_le f
        have := List.cons_lt_cons_iff.mp b
        omega
      subst a
      rw [List.cons_lt_cons_self] at b
      rw [←not_lt,List.cons_lt_cons_self,not_lt] at f
      cases z with
      | nil => exact (f.not_gt (List.nil_lt_cons ..)).elim
      | cons a z =>
        have ex : a = 9 := by
          have := R5ZHZYBare.head_le f
          have t := (List.cons_lt_cons_iff.mp b).resolve_right (fun k => List.not_lt_nil _ k.2)
          omega
        subst a;exact ⟨z,rfl⟩

theorem alternatives (g : Generated s) (e : rank s = R (slot n)) :
    (¬ Fork (code s) ∧ series false n <+: s.values ∧ series false n ≠ s.values) ∨
    (Fork (code s) ∧ [1,3,9] <+: s.values) := by
  have hi := (e.trans_lt (slot_upper n)).trans ((R5ZFullPairRank.between 0).2.1.trans_eq integer)
  have a : Two (code s) := fun _ _ _ _ p => Nat.le_of_lt_succ
    ((R5ZFullPairRank.Height.below (n:=2)).mp ((Table.code_rank s).trans_lt hi) p)
  rw [fork_iff a,Table.code_rank]
  rcases lt_or_ge (rank s) (OmegaY.PTO.rho (point false)) with h|h
  · exact .inl ⟨h.not_ge,good_prefix g (((R5ZHZYBare.squeeze n).trans_lt (space n)).trans_eq e.symm) h⟩
  exact .inr ⟨h,bad_prefix g h hi⟩

def FirstFork (s : ZeroY.Expr) : Prop := code s 1 0 0 2 ∧ code s 1 1 1 2

theorem first_of_prefix (e : [1,3,9] <+: s.values) : FirstFork s := by
  have two : Two (code (w false)) := fun _ _ _ _ a => nine_layer a
  obtain ⟨x,y,j,l,p,t⟩ := (fork_iff two).mpr nine_rank.symm.le
  have b : j < 3 := Table.bound t
  have r := Table.lt t
  obtain rfl : x = 0 := by omega
  obtain rfl : y = 1 := by omega
  obtain rfl : j = 2 := by omega
  have eq : (code s).take 3 = code (w false) := by
    rw [←code_take];apply congrArg code;apply ZeroY.Expr.ext
    exact (List.prefix_iff_eq_take.mp e).symm
  rw [←eq] at p t
  exact ⟨(Table.take_bit.mp p).2,(Table.take_bit.mp t).2⟩

theorem first_iff (g : Generated s) (h : rank s < rank (ZeroY.Expr.seed 3)) :
    FirstFork s ↔ OmegaY.PTO.rho (point false) ≤ rank s := by
  constructor
  · intro u
    rw [←nine_rank,←Table.code_rank]
    exact (triangle u.1 u.2 (by decide)).le
  exact fun l => first_of_prefix (bad_prefix g l h)
end R5ZBareReverse
