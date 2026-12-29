import R5SeriesAttach
import R5SeriesRise

/-! 高位入口后添 6 的精确控制根及逐次取下标后的双层出口。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open OmegaY.PTO (rho b child)
open R5PointWeak.Seam (entry)
noncomputable section
variable {K n t i j : ℕ} {g h : Addr}

def high (K t : ℕ) (z : 1 ≤ t ∧ t ≤ K+9) :=
  R5PointWeak.Seam.ext (show 1 ≤ K+1 by omega) (t:=t) z

theorem high_val (z : 1 ≤ t ∧ t ≤ K+9) :
    (high K t z).val.val = R5PointWeak.X (K+3) t := R5PointWeak.Seam.ext_values _ _

theorem high_size (z : 1 ≤ t ∧ t ≤ K+9) : (board (high K t z)).n = 6 := by
  rw [board,code_n,len,high_val];rfl

theorem high_pre (z : 1 ≤ t ∧ t ≤ K+9) : Same (board (high K t z)) (beginAt (K+1)) 5 :=
  code_front (front:=R5PointWeak.A (K+3)) (tail:=[t]) (tail':=[])
    (high_val z) (by rw [R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+1)];rfl)

theorem high_head (z : 1 ≤ t ∧ t ≤ K+9) : (board (high K t z)).take 5 = beginAt (K+1) :=
  take_eq (high_pre z) (by rw [high_size];decide) (begin_n (by omega : 1 ≤ K+1))

theorem high_2 (z : 1 ≤ t ∧ t ≤ K+9) : (board (high K t z)).take 2 = base (K+1) := by
  rw [← take_take _ (by decide : 2 ≤ 5),high_head,begin2 (by omega : 1 ≤ K+1)]

theorem high_cross (z : 1 ≤ t ∧ t ≤ K+9) : Cross (board (high K t z)) 2 1 := by
  intro h i j l q a
  refine ⟨?_,Nat.one_pos⟩
  rcases q.eq_or_lt with rfl|u
  · exact (begin_low (by omega : 1 ≤ K+1) l le_rfl ((high_pre z (by decide : 2 < 5)).mp a)).1
  let A := board (high K t z)
  have c {h i} (l : i < 2) (a : A h i 2) : h = G ∧ i = 0 :=
    (begin_attach K (Nat.zero_le _) l le_rfl (by rw [begin_n (by omega : 1 ≤ K+1)];decide)).mp
      ((high_pre z (by decide : 2 < 5)).mp a)
  by_contra n
  obtain ⟨x,y,v,r,e,_⟩ := code_order (high K t z).val u l a (fun t => n (c l t).1)
  have := (c r e).2;omega

theorem high_lower {s : ℕ} (z : 1 ≤ s+1 ∧ s+1 ≤ K+9) (m : 1 ≤ s ∧ s ≤ K+9) :
    ∃ g i, ∃ p : (board (high K (s+1) z)).Peak 5 g i, p.down = board (high K s m) := by
  have y := lower_code (s:=(high K (s+1) z).val) (t:=(high K s m).val)
    (front:=R5PointWeak.A (K+3)) (last:=s+1) (high_val z) (by omega) (high_val m)
  exact y

theorem five_edges (K : ℕ) (l : 2 ≤ i) :
    board (five K) h i 5 ↔ h = G ∧ (i=2 ∨ i=4) := by
  let p := five_peak K
  have s := high_pre (t:=5) (K:=K) (by omega)
  have eq {g i} (u : 2 ≤ i) (b : i < 4) : board (five K) g i 5 ↔ g = G ∧ i=2 := by
    have m := begin_peak (by omega : 1 ≤ K+1)
    constructor
    · intro e
      have eg := (p.high e).1.antisymm (minG e)
      have r := s (by decide : 4 < 5) |>.mp ((branch p.bit b (p.high e).1).mp e)
      have st := begin_seam (by omega : 1 ≤ K+1) (h:=g) u
      rw [m.right_iff u] at st
      exact st.mp ⟨r,eg.trans_lt (Addr.tip_left _ (by decide : 0 < 2) _ _)⟩
    rintro ⟨rfl,rfl⟩
    exact Table.trans (s (by decide : 4 < 5) |>.mpr
      (lower m.bit (Loc.of_bit (begin_link (by omega : 1 ≤ K+1))) (minG m.bit))) p.bit
  rcases lt_or_ge i 4 with u|u
  · rw [eq l u];simp [u.ne]
  constructor
  · intro e
    have eg := (p.high e).1.antisymm (minG e)
    exact ⟨eg,.inr ((p.high e).2 eg |>.antisymm u)⟩
  rintro ⟨rfl,rfl|rfl⟩
  · omega
  exact p.bit

def six (K : ℕ) := high K 6 (by omega)

theorem six_peak (K : ℕ) : (board (six K)).Peak 5 (bare 2 0) 2 := by
  obtain ⟨g,i,p,l⟩ := high_lower (K:=K) (s:=5) (by omega) (by omega)
  change _ = board (five K) at l
  have f : p.down G 4 5 := by rw [l]; exact (five_peak _).bit
  have s : Same (board (six K)) (beginAt (K+1)) 5 := high_pre _
  have t : ¬ p.down (bare 2 0) 2 5 := by
    rw [l];exact fun b => (Addr.tip_left _ (by decide : 0 < 2) _ _).ne
      ((five_edges K le_rfl).mp b).1.symm
  have k : i ≤ 2 := by
    by_contra! u
    apply t
    rw [p.left_iff u];apply (s p.left).mpr
    have m := p.left
    have q := begin_peak (by omega : 1 ≤ K+1)
    rcases (show i=3 ∨ i=4 by omega) with rfl|rfl
    · have a := y_high (by omega : 1 ≤ K+1)
      have b := a.bit
      rw [← begin4 (by omega : 1 ≤ K+1)] at b
      exact lower (take_bit.mp b).2 (Loc.head _ _ _) ((bare_mono _).monotone (by omega))
    exact q.bit
  have gg := ((p.right_iff (show i ≤ 4 by omega)).mp f).2
  have eq : i = 2 := k.antisymm (le_of_not_gt fun e =>
    gg.ne ((high_cross _ e (by decide : 2 ≤ 5) p.bit).1.symm))
  subst i
  obtain ⟨a,rfl⟩ := (low_or_own (high_cross _) p.bit).resolve_right gg.ne'
  have eq : a = 0 := Nat.eq_zero_of_not_pos fun e => t (p.edge_iff.mpr ⟨Loc.head _ _ _,bare_mono _ e⟩)
  subst a;exact p

end
end R5Series
