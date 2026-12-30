import R5Beyond
/-! 末 8、末 9 上方最先出现的真实未译局部余类点。 -/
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
variable {o v : Ordinal.{0}}

theorem next_core (d : 1 < o) (h : ω ^ o = o) : Closure.Residual (o * scale) := by
  have p := zero_lt_one.trans d
  have l : o < o * scale := by
    simpa using (isNormal_mul_right p).strictMono
      ((show 1 < ω ^ (ω : Ordinal.{0}) from one_lt_opow.mpr ⟨one_lt_omega0,omega0_pos.ne'⟩))
  have r : ω ^ (o + (ω : Ordinal.{0})) = o * scale := by rw [opow_add,h]
  refine ⟨d.trans l,r ▸ isPrincipal_add_omega0_opow _,?_⟩
  intro b e
  have a : 0 < b := by
    by_contra! t;rw [t.antisymm zero_le,zero_mul] at e;exact (p.trans l).ne e.symm
  have k : b < o * scale := by rw [e];simpa using (isNormal_mul_right a).strictMono one_lt_omega0
  have z : (⨆ n : ℕ, ω ^ (n : Ordinal.{0})) = scale := by
    rw [← (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,Ordinal.iSup_natCast]
  rw [← z,(isNormal_mul_right p).map_iSup bddAbove_of_small] at k
  obtain ⟨n,m⟩ := Ordinal.lt_iSup_iff.mp k
  have w := mul_le_mul_left m.le (ω : Ordinal.{0})
  rw [← e,mul_assoc,← opow_succ,Order.succ_eq_add_one,← Nat.cast_succ] at w
  exact w.not_gt ((isNormal_mul_right p).strictMono
    ((isNormal_opow one_lt_omega0).strictMono (natCast_lt_omega0 (n+1))))

theorem strict_limit (l : o < v) (d : 1 < o) (h : ω ^ o = o) (e : ω ^ v = v) : o * scale < v := by
  have a : (ω : Ordinal.{0}) ≤ o := by simpa [h] using ((isNormal_opow one_lt_omega0).monotone d.le)
  have b : IsPrincipal (· + ·) v := e ▸ isPrincipal_add_omega0_opow _
  have m := (isNormal_opow one_lt_omega0).strictMono (b l (a.trans_lt l))
  rw [opow_add,h,e] at m;exact m

theorem first_missing (K : ℕ) (a : o = M K ∨ o = N K) :
    (∀ t : GeneratedExpr, Window (K+1) t.val.val → o ≤ index t → index t < o * scale → ¬ Remain t.val.val) ∧
    ∃ s x, Window (K+1) s.val.val ∧ rho s = R x ∧ index s = o * scale ∧ Remain s.val.val ∧
      RemainB x.val.val ∧ sums.toOrdinary s.val.val = none ∧ sums.toWeak x.val.val = none := by
  have j := (limit_core K).1.trans (Higher.aboveJ K)
  have m := gap_nine K
  have f : ω ^ M K = M K := Ord.Vfixed (K+1) 1
  have g : ω ^ Level.root (K+1) = Level.root (K+1) := fixed (K:=K+1+2) (by omega)
  have u : M K ≤ o ∧ o < Level.root (K+1) ∧ ω ^ o = o := by
    rcases a with rfl|rfl
    · exact ⟨le_rfl,(Higher.under _).trans (above _).2,f⟩
    exact ⟨m.1.le,m.2.trans (above _).2,fixed_nine _⟩
  have p := j.trans_le u.1
  have d := next_core p u.2.2
  have b := strict_limit u.2.1 p u.2.2 g
  have l : o < o * scale := by
    simpa using (isNormal_mul_right (zero_lt_one.trans p)).strictMono
      (show 1 < scale from one_lt_opow.mpr ⟨one_lt_omega0,omega0_pos.ne'⟩)
  constructor
  · intro t w h k v
    obtain ⟨_,c,_,_,z,y,_⟩ := (remaining w).mp v
    exact k.not_ge (away c (h.lt_of_ne (fun e => a.elim (fun r => z (e.symm.trans r)) (fun r => y (e.symm.trans r)))))
  have z : o * scale ≠ N K := by
    rcases a with rfl|rfl
    · exact (strict_limit m.1 j f (fixed_nine K)).ne
    exact l.ne'
  obtain ⟨s,w,k⟩ := Level.of_lt (b.trans (show Level.root (K+1) < J (K+1) from by
    change rho (OmegaY.PTO.root (K+1+2)) < _
    rw [J,R5Global.less,R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+1+2)];exact .cons (.cons .nil)))
  change index s = _ at k
  let x := R5WEquality.iso s
  have e : rho s = R x := (R5HighIntegrate.rank R5WEquality.iso s).symm
  have r := u.1.trans_lt l
  have q : Remain s.val.val := by
    rw [remaining w,k]
    exact ⟨large_core w (k ▸ d.1) (k ▸ d.2.1),d,away d ((Higher.bound _).2.trans r),b,r.ne',z,fun h => (r.not_gt h).elim⟩
  have bad : ¬ Higher.Hit sums (raw s x) := by
    intro h
    have v := necessary _ (p:=raw s x) ((graph _ _ _).mp h) ((left _).mpr q.1)
    exact reject w e q (base _ v)
  have y : EqualRank s.val.val x.val.val := ⟨_,_,rfl,rfl,e⟩
  refine ⟨s,x,w,e,k,q,(remain_iff e).mp q,?_,?_⟩
  · by_contra n
    obtain ⟨f,h⟩ := Option.ne_none_iff_exists'.mp n
    exact bad (h.trans (congrArg some (((sums.sound h).identify y).mp rfl)))
  by_contra n
  obtain ⟨v,h⟩ := Option.ne_none_iff_exists'.mp n
  have t := (sums.inverse _ _).mpr h
  exact bad (by change sums.toOrdinary s.val.val = some x.val.val;rw [← ((sums.sound t).identify y).mpr rfl];exact t)

end R5Global.Layers.Beyond
