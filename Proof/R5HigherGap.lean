import R5HigherRows

/-! 精确剩余判据。末 5 以下全被化约，末 8 以下只剩未解的正父号首次跌落。 -/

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

def Miss (K : ℕ) (v : List ℕ) := CoreY K v ∧ weak.inner K v = none

def MissB (K : ℕ) (y : Forest) := CoreB K y ∧ ordinary.inner K y = none

theorem miss (v : Window (K+1) s.val.val) (a : 0 < index s) : ¬ Removed s.val.val ↔
    (index s < M K → Miss K (changeY K s.val.val)) := by
  have t : tag s.val.val = K+1 := Power.tier v
  rw [left_test,TestY]
  unfold Can
  rw [t,Nat.add_sub_cancel,edge_iff v,first v,Miss]
  simp [v,a]

theorem low_gap (v : Window (K+1) s.val.val) : Rest s.val.val ↔
    Closure.Core s.val.val ∧ Five K ≤ index s ∧ index s < Level.root (K+1) ∧
      (index s < M K → Miss K (changeY K s.val.val)) := by
  have j : J K < J K * ω := by simpa using (isNormal_mul_right (Jump.pos K)).strictMono one_lt_omega0
  rw [Rest,Layers.gap v]
  constructor
  · rintro ⟨⟨c,l,u⟩,r⟩
    refine ⟨c,?_,u,(miss v ((Jump.pos _).trans (j.trans_le l))).mp r⟩
    have b : Five K ≤ index s := le_of_not_gt fun h => r (cleared v
      (x:=R5WEquality.iso s) (R5HighIntegrate.rank R5WEquality.iso s).symm (j.le.trans l) h)
    exact b
  rintro ⟨c,l,u,m⟩
  exact ⟨⟨c,((bound _).1.trans_le l).le,u⟩,(miss v ((Jump.pos _).trans (j.trans ((bound _).1.trans_le l)))).mpr m⟩

theorem missB (v : Window (K+1) s.val.val) (e : rho s = R x) (a : 0 < index s) (l : index s < M K) :
    Miss K (changeY K s.val.val) ↔ MissB K (unplace x.val.val) := by
  obtain ⟨b,_⟩ := reduce v e a l
  change Miss K (takeDown K (raw s x)).1 ↔ MissB K (takeDown K (raw s x)).2
  rw [Miss,MissB,Figure.Gate.Zero.test b,← Option.not_isSome_iff_eq_none,← Option.not_isSome_iff_eq_none,
    Figure.Gate.Zero.weak_success b,Figure.Gate.Zero.ordinary_success b]

theorem miss_principal (v : Window (K+1) s.val.val) (a : 0 < index s) (l : index s < M K)
    (m : Miss K (changeY K s.val.val)) : IsPrincipal (· + ·) (index s) := by
  let x := R5WEquality.iso s
  have e : rho s = R x := (R5HighIntegrate.rank R5WEquality.iso s).symm
  obtain ⟨b,_⟩ := reduce v e a l
  obtain ⟨u,z,r,d⟩ := Figure.Gate.Zero.real b
  obtain ⟨y,k,_,f⟩ := Level.paired v e
  obtain rfl : y = z := Subtype.ext (Subtype.ext (f.symm.trans (congrArg Prod.snd r)))
  have c : Figure.Gate.Zero.Clean (takeDown K (raw s x)).1 := m.1.1
  rw [r] at c
  unfold index;rw [← k];exact Figure.Gate.Zero.principal d c

theorem five_form (K : ℕ) : Form K (raw (five (K+1)) (Ord.Mk (K+1))) := by
  rw [← Figure.Nest.Power.raw_cap]
  exact .base (.block .cap) (Figure.Gate.Zero.fixed_clean (Figure.Gate.short_block .cap) (Figure.Nest.Power.cap_matched K))

theorem at_form (v : Window (K+1) s.val.val) (b : Form K (raw t y)) (h : index s = R y) :
    s.val.val = (send K (raw t y)).1 := by
  obtain ⟨u,a,e,d⟩ := attach (Figure.Gate.Zero.slice b.short).1
    ((Figure.Gate.Zero.slice b.short).2.1.trans_lt (((Figure.Nest.rank_lt _ _).mpr b.short.2).trans (under _)))
  obtain rfl : s = u := Level.unique v a (h.trans (e.trans (Figure.Gate.Zero.slice b.short).2.1).symm)
  exact d

theorem erased (v : Window (K+1) s.val.val) (b : Form K (raw t y)) (h : R y ≤ index s) (u : index s < R y * ω) :
    Removed s.val.val := by
  rcases h.eq_or_lt with h|h
  · rw [at_form v b h.symm];exact form_free b
  have m := Nested.upper ((Figure.Nest.rank_lt _ _).mpr b.short.2) (Ord.Vfixed (K+1) 1)
  have p := b.short.1.info.1.trans h
  by_contra l
  exact u.not_ge (Ordinary.principal_le h (miss_principal v p (u.trans_le m) ((miss v p).mp l (u.trans_le m))))

theorem gap (v : Window (K+1) s.val.val) : Rest s.val.val ↔
    Closure.Core s.val.val ∧ Five K * ω ≤ index s ∧ index s < Level.root (K+1) ∧
      (index s < M K → Miss K (changeY K s.val.val)) := by
  rw [low_gap v];apply and_congr_right;intro _
  have l : Five K < Five K * ω := by
    simpa using (isNormal_mul_right (five_form K).short.1.info.1).strictMono one_lt_omega0
  refine ⟨fun ⟨b,m⟩ => ⟨?_,m⟩,fun ⟨a,b⟩ => ⟨l.le.trans a,b⟩⟩
  exact le_of_not_gt fun h => (miss v ((five_form K).short.1.info.1.trans_le b)).mpr m.2
    (erased v (five_form K) b h)

theorem gapB (v : Window (K+1) s.val.val) (e : rho s = R x) : Right x.val.val ↔
    Closure.Core s.val.val ∧ Five K * ω ≤ index s ∧ index s < Level.root (K+1) ∧
      (index s < M K → MissB K (unplace x.val.val)) := by
  rw [← right e,gap v]
  apply and_congr_right;intro _
  apply and_congr_right;intro a
  apply and_congr_right;intro _
  have h : 0 < Five K * ω := mul_pos (five_form K).short.1.info.1 omega0_pos
  exact forall_congr' (fun l => missB v e (h.trans_le a) l)

theorem exact_missing (v : Window (K+1) s.val.val) (h : Rest s.val.val) (l : index s < M K) :
    IsPrincipal (· + ·) (index s) ∧ Figure.Gate.indexY (changeY K s.val.val) <
      Figure.Gate.stopY (changeY K s.val.val) ∧
      Figure.Gate.spanY (changeY K s.val.val) ≠ (changeY K s.val.val).length := by
  obtain ⟨_,a,_,m⟩ := (low_gap v).mp h
  have b := m l
  have t := (bound K).1.trans_le a
  have p := (five_form K).short.1.info.1.trans_le a
  refine ⟨miss_principal v p l b,b.1.2.resolve_left ?_⟩
  let x := R5WEquality.iso s
  have e : rho s = R x := (R5HighIntegrate.rank R5WEquality.iso s).symm
  obtain ⟨d,_⟩ := reduce v e p l
  intro z
  have o := (Figure.Gate.Zero.below_j d).mp z
  obtain ⟨y,k,_,f⟩ := Level.paired v e
  change unplace x.val.val < _ at o;rw [f,← Figure.Nest.rank_lt,← jump_eq,k] at o
  exact o.not_ge (le_trans (by simpa using ((isNormal_mul_right (Jump.pos K)).strictMono one_lt_omega0).le) t.le)

end R5Global.Layers.Higher
