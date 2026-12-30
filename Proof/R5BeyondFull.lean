import R5BeyondGap
/-! 全窗口任意初段的程序覆盖，可只查局部指数的余类点。 -/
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
variable (g : Translation) {o v : Ordinal.{0}}

def Covered (K : ℕ) (o : Ordinal.{0}) := o < J K ∧ ∀ (s : GeneratedExpr) (x : Cut),
    Window K s.val.val → rho s = R x → index s = o → Range g (raw s x)

def Full (K : ℕ) (o : Ordinal.{0}) := ∀ v, v < o → Covered g K v

theorem result (v : Window K s.val.val) (e : rho s = R x) (h : Covered g K (index s)) :
    Higher.Success (run g) (raw s x) := pair _ (power _ (h.2 s x v e rfl))

theorem match_iff (a : Inner K (raw s x)) : Covered g K (R x) ↔ Range g (up K (raw s x)) := by
  have l := (inner a.1).mp a
  obtain ⟨b,v,_⟩ := Figure.Gate.Zero.slice a.1
  obtain ⟨y,d,r,_⟩ := Level.ordinary l
  have m : rho s = R y := a.1.1.info.2.trans r.symm
  have e : raw s y = up K (raw s x) := Prod.ext rfl d
  rw [← e]
  have w := Exponents.win b (v.trans_lt l)
  refine ⟨fun h => h.2 _ _ w m v,fun h => ⟨l,?_⟩⟩
  intro t z u f k
  obtain rfl := Level.unique w u (v.trans k.symm)
  obtain rfl := Figure.Gate.Anchor.eq_rank (m.symm.trans f)
  exact h

theorem zero (K : ℕ) : Covered g K 0 := by
  refine ⟨Jump.pos _,?_⟩
  intro s x w e u
  obtain rfl : s = OmegaY.PTO.root (K+2) := Level.unique w (Exponents.stamp_window _)
    (u.trans (wt_empty (base_size _).le).symm)
  have q : raw (OmegaY.PTO.root (K+2)) x = stamp K :=
    Prod.ext rfl (((show EqualRank (stamp K).1 x.val.val from ⟨_,_,rfl,rfl,e⟩).identify (Exponents.stamp_rank K)).mp rfl)
  rw [q];exact seed _ _

theorem one (K : ℕ) : Covered g K 1 := by
  obtain ⟨s,x,e,d⟩ := Figure.Gate.Zero.real (Figure.Gate.short_unit K)
  obtain ⟨y,f,k⟩ := Figure.Gate.unit_value K
  obtain rfl : x = y := Subtype.ext (Subtype.ext ((congrArg Prod.snd e).symm.trans f))
  have a := (inner d).mpr (k.trans_lt (limit_core K).1)
  rw [← k,match_iff _ a,← e]
  have r : up K (Figure.Gate.unit K) = cap (stamp K) := rfl
  rw [r];exact .cap (seed _ _) (Exponents.stamp_window _).1

theorem fill (h : ∀ v, v < o → Closure.Residual v → Covered g K v)
    (a : Inner K (raw s x)) (l : R x < o) : Range g (up K (raw s x)) := by
  induction s using (measure (fun u : GeneratedExpr => massY u.val.val)).wf.induction generalizing x with
  | h s ih =>
    by_cases c : CoreY s.val.val
    · have d : 1 ≤ R x := by simpa using Order.succ_le_iff.mpr a.1.1.info.1
      rw [← match_iff _ a]
      rcases d.eq_or_lt with e|e
      · rw [← e];exact one _ _
      exact h _ l ⟨e,(core_y a).mp c⟩
    by_cases z : Clean s.val.val
    · obtain ⟨p,b,u,e⟩ := last_three a z (of_not_not (not_and.mp c z))
      obtain ⟨t,y,rfl,_⟩ := Figure.Gate.Zero.real b.1
      obtain ⟨_,_,d,_,k⟩ := times_rank b u
      obtain ⟨rfl,rfl⟩ := Figure.Nest.raw_inj (e.trans d)
      have m : R y < R x := by rw [k];simpa using (isNormal_mul_right b.1.1.info.1).strictMono one_lt_omega0
      have r := (times_size b u).1;rw [← e] at r
      rw [e];exact .mul b u (ih _ r b (m.trans l))
    obtain ⟨p,q,b,d,f,e⟩ := (Figure.Gate.Zero.factor a.1).mp z
    obtain ⟨t,y,rfl,_⟩ := Figure.Gate.Zero.real b
    obtain ⟨u,w,rfl,_⟩ := Figure.Gate.Zero.real d
    obtain ⟨r,k⟩ := inner_parts b d f (e ▸ a)
    obtain ⟨_,_,j,_,v⟩ := Figure.Gate.Zero.add_rank b f.1 d ((Figure.Gate.Zero.below b f.1 d.1).mpr f.2)
    obtain ⟨rfl,rfl⟩ := Figure.Nest.raw_inj (e.trans j)
    obtain ⟨m,n,_⟩ := plus_size r k f
    rw [← e] at m n
    rw [e];rw [v] at l
    exact .sum r k f (ih _ m r ((self_le_add_right _ _).trans_lt l)) (ih _ n k ((self_le_add_left _ _).trans_lt l))

theorem full_iff (m : o ≤ J K) : Full g K o ↔ ∀ v, v < o → Closure.Residual v → Covered g K v := by
  refine ⟨fun a v l _ => a v l,fun h v l => ?_⟩
  rcases (show 0 ≤ v from zero_le).eq_or_lt with e|e
  · rw [← e];exact zero _ _
  obtain ⟨s,x,rfl,d⟩ := Short.exists K e ((l.trans_le m).trans (Higher.aboveJ K))
  have a := (inner d).mpr (l.trans_le m)
  exact (match_iff g a).mpr (fill g h a l)

theorem initial (K : ℕ) : Full g K scale := by
  rw [full_iff g (minimum (limit_core K))]
  exact fun _ l a => (l.not_ge (minimum a)).elim

theorem interval_iff (a : Covered g K o) : Full g K (o * scale) ↔ Full g K o := by
  have d : 0 < scale := opow_pos _ omega0_pos
  refine ⟨fun h v l => h _ (l.trans_le (Ordinal.le_mul_left _ d)),fun b => ?_⟩
  rw [full_iff g (away (limit_core K) a.1)]
  intro v l c
  rcases lt_trichotomy v o with e|e|e
  · exact b _ e
  · rw [e];exact a
  exact (l.not_ge (away c e)).elim

theorem product (a : Covered g K o) (l : 0 < o) (c : IsPrincipal (· + ·) o) : Covered g K (o * ω) := by
  obtain ⟨s,x,rfl,d⟩ := Short.exists K l (a.1.trans (Higher.aboveJ K))
  have b := (inner d).mpr a.1
  have f := (Figure.Gate.Zero.principal_iff d).mpr c
  obtain ⟨_,_,e,r,k⟩ := times_rank b f
  rw [← k,match_iff _ r,← e];exact .mul b f ((match_iff g b).mp a)

theorem sum_left (a : Covered g K o) (l : 0 < o) (c : IsPrincipal (· + ·) o)
    (b : Covered g K v) (u : v < o * ω) : Covered g K (o+v) := by
  rcases (show 0 ≤ v from zero_le).eq_or_lt with e|e
  · rw [← e,add_zero];exact a
  obtain ⟨s,x,rfl,d⟩ := Short.exists K l (a.1.trans (Higher.aboveJ K))
  obtain ⟨t,y,rfl,r⟩ := Short.exists K e (b.1.trans (Higher.aboveJ K))
  have i := (inner d).mpr a.1;have j := (inner r).mpr b.1
  have f := (Figure.Gate.Zero.principal_iff d).mpr c
  have m : Fits (raw s x) (raw t y) := ⟨f,(Figure.Gate.Zero.below d f r.1).mp u⟩
  obtain ⟨_,_,z,p,k⟩ := Figure.Gate.Zero.add_rank d f r u
  rw [← k,match_iff g (z ▸ inner_add i j m),← z]
  exact .sum i j m ((match_iff g i).mp a) ((match_iff g j).mp b)

end R5Global.Layers.Beyond
