import R5SeriesSix
import R5SeriesSixOrd

/-! 末添 6 与普通 (3,1) 的母项和任意孩子相互对应。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.PTO (rho b child)
open R5TriProbe (R node)
open R5Series.Ord (Jk mix)
open Ordinal
open scoped Ordinal
noncomputable section
variable {K n i j : ℕ} {g : Addr}

theorem six_down (K : ℕ) : (six_peak K).down = board (five K) := by
  obtain ⟨g,i,p,v⟩ := high_lower (K:=K) (s:=5) (by omega) (by omega)
  obtain ⟨rfl,rfl⟩ := p.unique (six_peak K)
  exact v

theorem sixPre (K n : ℕ) : (term (six_peak K) n).take 5 = beginAt (K+1) := by
  rw [term_cut _ _ le_rfl];exact high_head _

theorem sixFour (K n : ℕ) : (term (six_peak K) n).take 4 = prev K 0 := by
  rw [← take_take _ (show 4 ≤ 5 by decide),sixPre,prev,wrow_zero]

theorem sixBase (K : ℕ) : term (six_peak K) 0 = board (wrow K 0) := by
  rw [wrow_zero,term_zero];exact high_head _

theorem sixChain (K n : ℕ) : Linked (term (six_peak K) n) 2 (term (six_peak K) n).n := by
  apply links _ (by decide)
  · rw [six_down];exact (five_edges K le_rfl).mpr ⟨rfl,.inl rfl⟩
  intro i u v
  have a : Same (board (six K)) (board (wrow K 0)) 5 := by rw [wrow_zero];exact high_pre _
  exact (a v).mpr (by
    rcases (show i < 4 ∨ i = 4 by omega) with t|rfl
    · exact rep_links _ _ u t
    exact lower (rep_peak K 0).bit (Loc.of_bit ((wrow_same K 0 (by decide : 2 < 5)).mpr
      (begin_link (by omega : 1 ≤ K+1)))) (minG (rep_peak K 0).bit))

theorem sixGate (K n : ℕ) : Gate (term (six_peak K) n) 4 := by
  let p := six_peak K
  have t : Same (term p n) (board (wrow K 0)) 5 := by
    rw [wrow_zero,← show beginAt (K+1) = board _ from rfl,← sixPre K n];exact (take_same _ _).symm
  have d : (term p n).Peak 4 (bare 2 0) 2 := (rep_peak K 0).transport (t.symm (by decide : 4 < 5))
  refine ⟨by rw [term_n];exact (show 4 < 5 by decide).trans_le (border_ge _ _ _),
    (high_cross (K:=K) (t:=6) (by omega)).next p le_rfl _,sixChain _ _,d,?_,?_⟩
  · intro g i h
    rw [d.right_iff h,t (by decide : 4 < 5),← (rep_peak K 0).right_iff h];exact rep_down _ _ h
  intro h i j y b l k
  cases n with
  | zero => rw [term_n] at k;change j < 5 at k;omega
  | succ n =>
    constructor
    · intro e
      have v := first_link p l (by omega) e y
      rw [six_down] at v
      exact (five_edges K y).mp v
    rintro ⟨rfl,rfl|rfl⟩
    · exact sixChain K _ (by omega) k
    have first : term p (n+1) G 4 5 := take_bit.mpr
      ⟨(show 5 ≤ j by omega).trans_lt (k.trans_eq (term_n _ _)),((tiles p _).start
        (Nat.lt_succ_self _)).mpr (by rw [six_down];exact (five_peak _).bit)⟩
    rcases (show 5 ≤ j by omega).eq_or_lt with rfl|m
    · exact first
    have q : j-(5-2) < (term p n).n := by
      rw [term_n,border,Nat.succ_mul] at k;rw [term_n,border];omega
    have h' := (periodic p n).carry q (sixChain K n (by omega) q)
    rw [push_right (show 2 ≤ j-(5-2) by omega),Nat.sub_add_cancel (by omega),push_at,
      map_left (valid first) (show G.size ≤ 2 by decide)] at h'
    exact Table.trans first h'

theorem sixPrec (K n : ℕ) : EqualFixed ((term (six_peak (K+1)) n).take 4) (node (K+1)) := by
  refine ⟨?_,base_fix _,Ord.node_ready _⟩
  rw [sixFour,prev_zero,base_eq]

theorem sixSub (K n : ℕ) : EqualFixed (term (six_peak (K+1)) n)
    (R5PointAnchor.child (mix (K+1)) n) := by
  induction n with
  | zero =>
    rw [Ord.mixzero,sixBase,← Ord.M_zero]
    refine ⟨?_,?_,Ord.M_ready _ _⟩
    · rw [wrow_local];exact (orow_rank K 0).symm
    change ω ^ R (orow _ 0) = R (orow _ 0)
    rw [orow_rank];exact level_fixed _ _
  | succ n ih =>
    refine substitution _ (sixGate _ _) (sixPrec _ _) ?_ (Ord.mixnext _ _ ih.ready)
    change wt 5 (term (six_peak (K+1)) (n+1)) = _
    rw [shift_rank (six_peak (K+1)) n (high_cross (K:=K+1) (t:=6) (by omega)),ih.eq]
    intro g i t c
    rw [six_down] at c
    exact ⟨((five_edges _ t).mp c).1,by decide⟩

theorem six_attach (K : ℕ) : Attached (board (six K)) 0 2 := by
  intro g i j l b y t
  have s : Same (board (six K)) (beginAt (K+1)) 5 := high_pre _
  have u : (board (six K)).n = 6 := high_size _
  rcases lt_or_ge j 5 with e|e
  · exact (s e).trans (begin_attach K l b y (e.trans_eq (begin_n (by omega : 1 ≤ K+1)).symm))
  obtain rfl : j=5 := by omega
  have p := six_peak K
  constructor
  · intro a
    exact (begin_attach K l b le_rfl (by rw [begin_n (by omega : 1 ≤ K+1)];decide)).mp
      ((s (by decide : 2 < 5)).mp ((branch p.bit b (p.high a).1).mp a))
  rintro ⟨rfl,rfl⟩
  exact Table.trans ((s (by decide : 2 < 5)).mpr (begin_link (by omega : 1 ≤ K+1))) p.bit (minG p.bit)

theorem six_children (K n : ℕ) : rho (child (six (K+1)) n) =
    R (R5PointAnchor.child (mix (K+1)) n) := by
  have y := sixSub K n
  have m := sixPrec K n
  have g := wt_take (d:=2) (by decide : 2 ≤ 4) (sixGate (K+1) n).wide
  rw [m.eq,y.eq,base_eq] at g
  rw [← core,native (six (K+1)) (show (board (six (K+1))).n = 6 from high_size _) (six_peak (K+1)),
    wt_power (cross_zero _ _) (by decide : 0 < 2) ((six_attach _).next _ le_rfl _),
    term_cut _ _ (by decide),y.eq]
  have eq : (board (six (K+1))).take 2 = base (K+2) := high_2 _
  rw [eq,show wt 0 (base (K+2)) = b (K+2) from core _]
  exact R5TriAnchor.attach_fixed (fixed (by omega)) y.fixed g

theorem six_eq (K : ℕ) : rho (six (K+1)) = R (mix (K+1)) := by
  have v : (⨆ n, rho (child (six (K+1)) n)) = rho (six (K+1)) :=
    R5PointWeak.Seam.ext_lub (by omega : 1 ≤ K+2) (by omega) (by decide : 1 < 6)
  have h : R5PointAnchor.Live (R5PointAnchor.code (mix (K+1))) := ⟨_,_,_,_,Ord.mixcode _⟩
  rw [← v,R5PointAnchor.rank_limit h]
  exact congrArg iSup (funext (six_children K))

end
end R5Series
