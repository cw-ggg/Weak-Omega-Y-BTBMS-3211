import R5HigherRun

/-! 末 8 的秩是本次整段归约的上界。两侧独立可判。 -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Layers.Higher
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index Roof pack Occupied)
open R5Series.Figure.Gate.Zero (Side Form CoreY CoreB)
open R5Series.Figure.Gate.Zero.Side (weak ordinary)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window low Can)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY stop)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank chambers)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K j r n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
open R5Series.Figure.Gate (offset)

theorem aboveJ (K : ℕ) : J K < M K := by
  rw [M,← eight_eq,J,R5Global.less,eight,high_val,R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2)]
  exact .cons (.cons (.cons (.cons (.cons .nil))))

theorem eight_local (K : ℕ) : Local K (raw (eight (K+1)) (Ord.V (K+1) 2)) := by
  refine ⟨_,_,rfl,?_⟩
  have h : Level.root K < M K := by
    apply lt_trans _ (aboveJ K)
    change rho (OmegaY.PTO.root (K+2)) < _
    rw [J,R5Global.less,R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2)]
    exact .cons (.cons .nil)
  have b : IsPrincipal (· + ·) (M K) := by rw [M,← Ord.Vfixed (K+1) 1];exact isPrincipal_add_omega0_opow _
  rw [eight_eq,Power.power_eq (fixed (K:=K+2) (by omega)),b.add_eq_right h]
  exact (Ord.Vfixed (K+1) 1).symm

theorem endpoint (K : ℕ) : ∃ s, Window (K+1) s.val.val ∧ index s = M K ∧ s.val.val = edge K := by
  have l : (raw (eight (K+1)) (Ord.V (K+1) 2)).1 < limit K := by
    change (eight (K+1)).val.val < _
    rw [eight,high_val];exact .cons (.cons (.rel (by decide : 2 < 3)))
  obtain ⟨t,y,e,b,z,h⟩ := local_lt (eight_local K) l
  obtain ⟨rfl,rfl⟩ := Figure.Nest.raw_inj e
  obtain ⟨s,w,d,f⟩ := attach b (z.trans_lt h)
  refine ⟨s,w,d.trans z,?_⟩
  rw [f,eight,high_val];rfl

theorem edge_iff (a : Window (K+1) s.val.val) : s.val.val < edge K ↔ index s < M K := by
  obtain ⟨u,b,h,e⟩ := endpoint K
  rw [← e,← R5Global.less,Level.equal a b,← h]

theorem transport (a : Short K p) : Window (K+1) (send K p).1 ∧
    low (K+1) < (send K p).1 ∧ (send K p).1 < edge K := by
  obtain ⟨s,x,w,f,e⟩ := (raised a).1
  have z : raw s x = send K p := Prod.ext w f
  have b := check a;rw [← z] at b ⊢
  obtain ⟨h,i,j⟩ := (check_iff e).mp b
  exact ⟨h,(first h).mpr i,(edge_iff h).mpr j⟩

theorem blocked (d : Roof K j r p) (a : Short K q) (l : q.2 < p.2) :
    ¬ CoreY K (pack j r p q).1 := by
  have m := small d a l
  apply mt (Figure.Gate.Zero.test m).mp
  intro h
  rw [CoreB,← Figure.Nest.Power.zero_row,Figure.Gate.start] at h
  have t : (Figure.cut p j).2 < (pack j r p q).2 := by
    rcases Nat.eq_zero_or_pos r with rfl|g
    · have w : Figure.Gate.Zero.Image K j p (Figure.Gate.Zero.whole j p q) := ⟨_,a.1,l,rfl⟩
      exact (w.spec d).2.2.1
    have u : Occupied K j r p (pack j r p q) := ⟨_,a.1,l,rfl⟩
    have b := (u.window d g).front
    have f : (Figure.cut p j).1 < (pack j r p q).1 := by
      apply lt_of_le_of_ne (b.symm.trans_le (Figure.Gate.pre_le _ _))
      intro e
      have z := Figure.Gate.prefix_len d
      rw [e] at z;exact (u.window d g).long.ne z.symm
    exact (Figure.Gate.lt (d.good.pre d.wide).rank (u.matched d g).rank).mp f
  have f := (Figure.Gate.band_iff (p:=Figure.cut p j) (d.good.pre d.wide).rank K).mp
    (Figure.Gate.Piece.good (d.good.pre d.wide)).band
  obtain ⟨b,c⟩ := h.2.resolve_left ((f.1.trans_lt t).not_gt)
  rcases Nat.eq_zero_or_pos r with rfl|g
  · have w : Figure.Gate.Zero.Image K j p (Figure.Gate.Zero.whole j p q) := ⟨_,a.1,l,rfl⟩
    have z := (w.window d).indices (w.spec d).1
    have x := (w.window d).stops (w.spec d).1
    change Figure.Gate.indexB (Figure.Gate.Zero.whole j p q).2 < Figure.Gate.stopB (Figure.Gate.Zero.whole j p q).2 at b
    rw [z.2,x.2,offset,if_neg (by omega)] at b;omega
  have u : Occupied K j r p (pack j r p q) := ⟨_,a.1,l,rfl⟩
  exact c ((u.whole d g).2.trans (Figure.Nest.Floor.wide _))

end R5Global.Layers.Higher
