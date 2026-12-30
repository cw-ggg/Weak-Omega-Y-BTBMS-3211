import R5BeyondInterval
/-! 旧程序在整个末 8 至下一种子的余类上双向拒绝。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Layers.Beyond
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index Roof pack Occupied)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window low Can)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY massY massB)
open R5Series.Figure.Gate.Zero (Clean Fits add)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank chambers)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K j r n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
open Higher (M)

theorem old_removed (a : Window (K+1) s.val.val) (_e : rho s = R x)
    (h : Higher.Hit Higher.source (raw s x)) : Higher.Removed s.val.val := by
  have b : Figure.tierY s.val.val = K+1 := Power.tier a
  rw [Higher.Hit,Higher.source,Translation.merge_iff,Translation.merge_iff] at h
  rcases h with (d|d)|d
  · obtain ⟨k,m⟩ := (Figure.Nest.graph _ _).mp d
    obtain rfl : k = K+1 := m.matched.tier.symm.trans b
    exact (a.2.2.not_ge (m.matched.header.symm.trans_le (Figure.Gate.pre_le _ _))).elim
  · obtain ⟨k,p,u,_,m⟩ := (Layers.fwd nested).mp d
    change (if tag p.1 = k then R5Translator.nested.toOrdinary p.1 else none) = _ at m
    split at m
    · next t =>
      obtain ⟨i,v⟩ := (Figure.Nest.graph _ _).mp m
      obtain rfl : i = k := v.matched.tier.symm.trans t
      have l : Short i p := Figure.Gate.short_block (.of_inside v)
      have z : tag s.val.val = i+1 := (congrArg tag (congrArg Prod.fst u)).trans (Exponents.Tier.tag_change _ _)
      obtain rfl : i = K := Nat.succ.inj (z.symm.trans b)
      exact ⟨i,p,l,congrArg Prod.fst u,.inr (Figure.Gate.Zero.seed (.block (.of_inside v)))⟩
    contradiction
  obtain ⟨k,t⟩ := (Figure.Gate.Zero.graph _ _).mp d
  obtain rfl : k = K+1 := t.tier.1.symm.trans b
  exact (a.2.2.not_ge t.band.low).elim

theorem not_old (a : Window (K+1) s.val.val) (e : rho s = R x) (c : Closure.Core s.val.val)
    (l : M K ≤ index s) (u : index s < Level.root (K+1)) :
    Higher.Rest s.val.val ∧ Higher.sums.toOrdinary s.val.val = none ∧ Higher.sums.toWeak x.val.val = none := by
  have h : Higher.Rest s.val.val := (Higher.gap a).mpr
    ⟨c,(Higher.above_five K).trans l,u,fun v => (l.not_gt v).elim⟩
  have bad : Higher.sums.toOrdinary s.val.val ≠ some x.val.val := fun d =>
    h.2 (old_removed a e (Higher.necessary _ (p:=raw s x) ((Higher.graph _ _ _).mp d) h))
  have r : EqualRank s.val.val x.val.val := ⟨_,_,rfl,rfl,e⟩
  refine ⟨h,?_,?_⟩
  · by_contra w
    obtain ⟨f,d⟩ := Option.ne_none_iff_exists'.mp w
    exact bad (d.trans (congrArg some (((Higher.sums.sound d).identify r).mp rfl)))
  by_contra w
  obtain ⟨v,d⟩ := Option.ne_none_iff_exists'.mp w
  have z := (Higher.sums.inverse _ _).mpr d
  exact bad (by rw [← ((Higher.sums.sound z).identify r).mpr rfl];exact z)

theorem large_core (v : Window K s.val.val) (h : 1 < index s) (p : IsPrincipal (· + ·) (index s)) :
    Closure.Core s.val.val := by
  obtain ⟨t,x,k,d⟩ := Short.exists K (zero_lt_one.trans h) ((Level.bounded v).trans (Higher.aboveJ K))
  obtain ⟨b,m,_⟩ := Figure.Gate.Zero.slice d
  obtain rfl := identify (Level.slice v) b (m.trans k).symm
  have c := (Figure.Gate.Zero.principal_iff d).mpr (k ▸ p)
  have l : 2 < s.val.val.length := (Figure.Gate.Zero.lower d).1
  refine ⟨v.1,fun e => by rw [e] at l;contradiction,?_⟩
  intro w e
  rw [e,List.length_append,List.length_singleton] at l
  have u : 3 ≤ w.length := by
    by_contra! bad
    have f : w = [1,K+4] := by
      have i : s.val.val.take 2 = [1,K+4] := (Figure.Gate.Zero.lower d).2.2.1
      rw [e,List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)] at i;exact i
    have z := (d.1.equal (Figure.Gate.short_unit K).1).mp (by rw [raw,e,f];rfl)
    obtain ⟨y,r,o⟩ := Figure.Gate.unit_value K
    obtain rfl : y = x := Subtype.ext (Subtype.ext (z.trans r).symm)
    exact h.ne (o.symm.trans k)
  rw [Clean,e,List.drop_append_of_le_length u] at c
  exact c (List.mem_append_right _ List.mem_cons_self)

theorem root_core (K : ℕ) : Closure.Residual (Level.root K) := by
  change Closure.Residual (rho (OmegaY.PTO.root (K+2)))
  rw [← Closure.core_iff]
  change Closure.Core [1,K+4]
  refine ⟨(Exponents.stamp_window K).1,by simp,?_⟩
  intro w e;have v := congrArg List.getLast? e;simp at v

variable {o : Ordinal.{0}}

theorem new_pairs (K m : ℕ) (l : o = M K ∨ o = N K) (a : Window (K+1) s.val.val) (e : rho s = R x)
    (b : index s = o * ω ^ (m : Ordinal.{0})) :
    Higher.Success sums (raw s x) ∧ Higher.Rest s.val.val ∧
      Higher.sums.toOrdinary s.val.val = none ∧ Higher.sums.toWeak x.val.val = none ∧ (0 < m → ¬ Rest s.val.val) := by
  have h : Covered source (K+1) o ∧ M K ≤ o ∧ o < Level.root (K+1) ∧ IsPrincipal (· + ·) o := by
    rcases l with rfl|rfl
    · exact ⟨solved_eight _,le_rfl,(Higher.under _).trans (above _).2,by rw [M,← Ord.Vfixed (K+1) 1];exact isPrincipal_add_omega0_opow _⟩
    exact ⟨solved_nine _,(gap_nine _).1.le,(gap_nine _).2.trans (above _).2,by rw [← fixed_nine K];exact isPrincipal_add_omega0_opow _⟩
  obtain ⟨u,v,z,c⟩ := h
  have t := ((limit_core K).1.trans (Higher.aboveJ K)).trans_le v
  have f := powers_of _ u (zero_lt_one.trans t) c m
  have r : o ≤ index s := (Ordinal.le_mul_left _ (opow_pos _ omega0_pos)).trans_eq b.symm
  have j : index s < Level.root (K+1) := b.trans_lt (lt_of_lt_of_le
    ((isNormal_mul_right (zero_lt_one.trans t)).strictMono
      ((isNormal_opow one_lt_omega0).strictMono (natCast_lt_omega0 m))) (away (root_core _) z))
  obtain ⟨q,y,i⟩ := not_old a e (large_core a (t.trans_le r) (b ▸ f.2.2)) (v.trans r) j
  refine ⟨result _ a e (b ▸ f.1),q,y,i,?_⟩
  intro l h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  rw [Nat.cast_succ,← Order.succ_eq_add_one,opow_succ,← mul_assoc] at b
  exact ((local_gap a).mp h).2.2.2 _ b

theorem witness (K m : ℕ) (l : o = M K ∨ o = N K) :
    ∃ s x, Window (K+1) s.val.val ∧ rho s = R x ∧ index s = o * ω ^ (m : Ordinal.{0}) ∧
      Higher.Success sums (raw s x) ∧ Higher.Rest s.val.val ∧
      Higher.sums.toOrdinary s.val.val = none ∧ Higher.sums.toWeak x.val.val = none ∧ (0 < m → ¬ Rest s.val.val) := by
  have d := high_interval K m 1 l (v:=o * ω ^ (m : Ordinal.{0})) (by simp)
    (by simp only [Nat.cast_one,mul_one];exact lt_add_of_pos_right _ (show 0 < scale from opow_pos _ omega0_pos))
  obtain ⟨s,v,b⟩ := Level.of_lt d.1
  have e := (R5HighIntegrate.rank R5WEquality.iso s).symm
  exact ⟨s,_,v,e,b,new_pairs K m l v e b⟩

theorem strict : {p | Higher.Hit Higher.sums p} ⊂ {p | Higher.Hit sums p} := by
  refine ⟨fun _ h => (old_sums h).1,fun h => ?_⟩
  obtain ⟨s,x,_,_,_,t,_,d,_⟩ := witness 0 1 (.inl rfl)
  have m : Higher.Hit Higher.sums (raw s x) := h t.1
  rw [Higher.Hit,raw,d] at m;contradiction

theorem strictY : {w | Rest w} ⊂ {w | Higher.Rest w} := by
  refine ⟨fun _ h => h.1,fun h => ?_⟩
  obtain ⟨_,_,_,_,_,_,t,_,_,d⟩ := witness 0 1 (.inl rfl)
  exact d (by decide) (h t)

theorem strictB : {f | Right f} ⊂ {f | Higher.Right f} := by
  refine ⟨fun _ h => h.1,fun h => ?_⟩
  obtain ⟨_,_,_,e,_,_,t,_,_,d⟩ := witness 0 1 (.inl rfl)
  exact d (by decide) ((right e).mpr (h ((Higher.right e).mp t)))

end R5Global.Layers.Beyond
