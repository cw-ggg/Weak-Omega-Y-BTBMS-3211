import R5GlobalPowerSkip

/-! 整个主项区间均有真实的局部指数，两侧可以用同一序数作参数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Global.Level
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Series.Figure.Nest (Real)
open R5Series.Figure (Data raw)
open R5Global.Power (Window Span)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho b)
open R5PointWeak.Seam (entry)
open R5TriProbe (R node)
open R5WReselectReview (Cut)
open R5PointAnchor (child attach)
open R5Translator (EqualRank)
open Ordinal
open scoped Ordinal
noncomputable section
variable {K : ℕ} {A B : Table} {s t : GeneratedExpr} {x y : Cut} {p : Data}

abbrev J (K : ℕ) := rho (entry (K+2))
abbrev root (K : ℕ) := b (K+2)

theorem pos (K : ℕ) : 0 < root K := by
  rw [root,← fixed (by omega : 1 ≤ K+2)];exact opow_pos _ omega0_pos

structure Slice (K : ℕ) (A : Table) : Prop where
  real : Real A
  base : A.take 2 = R5Series.base (K+2)
  attached : Attached A 0 2

theorem Slice.bound (s : Slice K A) : 2 ≤ A.n := by
  have w := congrArg Table.n s.base;rw [take_n,base_size] at w;omega

theorem Slice.cross {d : ℕ} (v : Slice K A) (l : 0 < d) : Cross A 2 d :=
  fun ⦃_ _ _⦄ u q t => ⟨((v.attached (Nat.zero_le _) u q (Table.bound t)).mp t).1,l⟩

theorem Slice.rank (a : Slice K A) : wt 0 A = root K * ω ^ wt 2 A := by
  have k : wt 0 (R5Series.base (K+2)) = root K := R5Series.core _
  rw [wt_power (cross_zero _ _) (by decide : 0 < 2) a.attached,a.base,k]

theorem slice (a : Window K s.val.val) : Slice K (board s) := by
  obtain ⟨_,u⟩ := Power.span a
  exact ⟨u.real,u.base,u.fromA⟩

theorem exponent {a c : Ordinal.{0}} (t : root K * ω ^ a < root K * ω ^ c) : a < c :=
  ((isNormal_opow one_lt_omega0).strictMono.lt_iff_lt).mp
    ((isNormal_mul_right (pos K)).strictMono.lt_iff_lt.mp t)

theorem bounded (a : Window K s.val.val) : wt 2 (board s) < J K := by
  have k := (Power.test.mp a).2.2
  rw [← R5Series.core,(slice a).rank] at k
  exact lt_of_le_of_lt ((Ordinal.right_le_opow _ one_lt_omega0).trans
    (Ordinal.le_mul_right _ (pos K))) k

theorem of_lt {o : Ordinal.{0}} (h : o < J K) : ∃ s : GeneratedExpr,
    Window K s.val.val ∧ wt 2 (board s) = o := by
  let v : 1 ≤ K+2 := by omega
  have j : J K = ⨆ n, R5PointWeak.z (K+4) n := by
    rw [R5TriAnchor.jump_limit (fixed v) _ (z0 (K+2)) (z_next (K+2)),← entry_rank v]
  rw [j] at h
  obtain ⟨n,u⟩ := Ordinal.lt_iSup_iff.mp h
  rw [← local_value v n] at u
  obtain ⟨A,B,q,e⟩ := (Span.seed K n).descend u.le
  obtain ⟨y,rfl⟩ := q.real
  have a : Slice K (board y) := ⟨q.real,q.base,q.fromA⟩
  refine ⟨y,Power.test.mpr ⟨(atom_iff _).mpr ?_,?_,?_⟩,e⟩
  · rw [← R5Series.core,a.rank,Power.power_eq (fixed v)]
    exact ⟨opow_pos _ omega0_pos,isPrincipal_add_omega0_opow _⟩
  · rw [← R5Series.core,a.rank];exact Ordinal.le_mul_left _ (opow_pos _ omega0_pos)
  rw [← R5Series.core,a.rank,e]
  have w := (Span.seed K n)
  have f : Slice K (term (begin_peak v) n) := ⟨w.real,w.base,w.fromA⟩
  refine lt_trans ((isNormal_mul_right (pos K)).strictMono ((isNormal_opow one_lt_omega0).strictMono u)) ?_
  rw [← f.rank]
  exact (by rw [← R5Series.core];exact lt_wt (term_step (begin_peak v) (begin_n v) (by decide) n))

theorem unique (a : Window K s.val.val) (c : Window K t.val.val)
    (u : wt 2 (board s) = wt 2 (board t)) : s = t := by
  apply (typein_inj OmegaY.PTO.Before).mp
  change rho s = rho t
  rw [← R5Series.core,← R5Series.core,(slice a).rank,(slice c).rank,u]

theorem equal (a : Window K s.val.val) (c : Window K t.val.val) :
    rho s < rho t ↔ wt 2 (board s) < wt 2 (board t) := by
  rw [← R5Series.core,← R5Series.core,(slice a).rank,(slice c).rank,
    (isNormal_mul_right (pos K)).strictMono.lt_iff_lt,(isNormal_opow one_lt_omega0).strictMono.lt_iff_lt]

theorem same_K (a : Window K s.val.val) {k : ℕ} (u : Window k s.val.val) : k = K :=
  (Power.tier u).symm.trans (Power.tier a)

theorem image (a : Window K s.val.val) : Power.Image s.val.val ↔
    root K ≤ wt 2 (board s) ∧ IsPrincipal (· + ·) (wt 2 (board s)) := by
  constructor
  · rintro ⟨t,u,q⟩
    have e : EqualRank t.val.val (R5WEquality.iso t).val.val :=
      ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso t).symm⟩
    have c : Window (Power.tag t.val.val) s.val.val := q ▸ (Power.sound (p:=(t.val.val,_)) e u).2
    have v : Window K t.val.val := (same_K a c) ▸ (show Window (Power.tag t.val.val) t.val.val from u)
    obtain ⟨y,b,d⟩ := Power.weak v
    obtain rfl : y = s := Subtype.ext (Subtype.ext (b.trans q.symm))
    rw [← R5Series.core,(slice a).rank] at d
    have m := (isNormal_opow one_lt_omega0).strictMono.injective
      ((isNormal_mul_right (pos K)).strictMono.injective d)
    rw [m];exact ⟨(Power.test.mp v).2.1,((atom_iff _).mp u.1).2⟩
  rintro ⟨l,u⟩
  obtain ⟨t,h,_⟩ := OmegaY.PTO.below (bounded a)
  have v : Window K t.val.val := Power.test.mpr ⟨(atom_iff _).mpr (by rw [h];exact ⟨(pos K).trans_le l,u⟩),
    by rw [h];exact l,by rw [h];exact bounded a⟩
  obtain ⟨y,d,b⟩ := Power.weak v
  obtain rfl : y = s := (typein_inj OmegaY.PTO.Before).mp (show rho y = rho s by
    rw [b,h,← R5Series.core,(slice a).rank])
  exact ⟨t,by unfold Power.Can Power.tag;rw [Power.tier v];exact v,d⟩

end
end R5Global.Level
