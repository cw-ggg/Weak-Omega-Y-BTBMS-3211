import R5PowersWeak
/-! 三个统一的局部拼接入口。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Global.Layers.Powers
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index unit pullB)
open R5Series.Figure.Gate.Fall (four raise powerB undoY unpower)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY massY massB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal OneY.PairPTO
open scoped Ordinal
open Beyond (Inner up strip Check)
variable {K : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
variable {o v : Ordinal.{0}}

def Basis (K : ℕ) (p : Data) := ∃ s x t y, p = raw s x ∧ Inner K p ∧ Door K s x t y

theorem basis (a : Inner K (raw s x)) (c : IsPrincipal (· + ·) (R x)) (z : Space K (board s))
    (e : ∃ y, R5PointAnchor.code y = (R5PointAnchor.code x).snoc R5PointAnchor.duo) : Basis K (raw s x) := by
  obtain ⟨A,b,m⟩ := z
  obtain ⟨t,rfl⟩ := b.slice.real
  obtain ⟨y,d⟩ := e
  have h := (Figure.Gate.Zero.principal_iff a.1).mpr c
  obtain ⟨l,k,_⟩ := Figure.Gate.Zero.slice a.1
  exact ⟨s,x,t,y,rfl,a,a.1.1,l,k,h,(Figure.Gate.Zero.ordinary_iff a.1).mp h,b,m,d⟩

theorem basic (K : ℕ) : Basis K (unit K) := by
  obtain ⟨s,x,e,h⟩ := Figure.Gate.Zero.real (Figure.Gate.short_unit K)
  obtain ⟨y,d,v⟩ := Figure.Gate.unit_value K
  obtain rfl : x = y := Subtype.ext (Subtype.ext ((congrArg Prod.snd e).symm.trans d))
  rw [e]
  exact basis ((Beyond.inner h).mpr (v.trans_lt (Beyond.limit_core K).1))
    ((Figure.Gate.Zero.principal_iff h).mp (by change Figure.Gate.Zero.Clean (raw s x).1;rw [← e];simp [Figure.Gate.Zero.Clean,unit]))
    (unit_space (congrArg Prod.fst e.symm)) (first_column _ (by rw [R5PointAnchor.code,← d];simp [unit,R4Validity.enc_node,R4Validity.col];rfl))

def shift (K : ℕ) (p : Data) : Data := (changeY (K+1) p.1,p.2)

theorem raised_basis (a : Local K (raw s x)) (l : s.val.val < limit K)
    (u : ∀ w : List ℕ, s.val.val ++ w < limit K) (c : ω ^ R x = R x) (z : Space K (board s))
    (e : ∃ y, R5PointAnchor.code y = (R5PointAnchor.code x).snoc R5PointAnchor.duo) :
    Basis (K+1) (shift K (raw s x)) := by
  obtain ⟨_,_,d,_,b,h⟩ := local_lt a l
  obtain ⟨rfl,rfl⟩ := Figure.Nest.raw_inj d
  have m : ∀ y : GeneratedExpr, Level.Slice K (board y) → y.val.val.take (board s).n = s.val.val → index y < Y K := by
    intro y f t
    apply (local_le f).trans_lt
    rw [core,Y,R5Global.less,R5PointWeak.y_values]
    have r := u (y.val.val.drop (board s).n)
    rw [← t,List.take_append_drop] at r;exact r
  obtain ⟨t,v,w,r,p⟩ := transport z m
  have j := w.trans b
  have o : 0 < R x := by rw [← c];exact opow_pos _ omega0_pos
  have i : Index (K+1) (raw t x) := ⟨_,_,rfl,o,by rw [← core,v.rank];unfold index at j;rw [j]⟩
  rw [show shift K (raw s x) = raw t x from Prod.ext r.symm rfl]
  exact basis (Beyond.inner_of i (h.trans (Layers.bound _))) (c ▸ isPrincipal_add_omega0_opow _) p e

theorem eight (K : ℕ) : Basis (K+1) (shift K (Beyond.eightAt K)) := by
  have a := Beyond.eight_here K
  have m (w : List ℕ) : (Beyond.eightAt K).1 ++ w < limit K := .cons (.cons (.rel (by decide : 2 < 3)))
  rw [Beyond.eight_raw] at a m ⊢
  exact raised_basis a (by simpa [raw] using m []) m (Ord.Vfixed _ 1) (eight_space _) (band_column _ 1)

theorem nine (K : ℕ) : Basis (K+1) (shift K (Beyond.nineAt K)) := by
  have a := Beyond.nine_here K
  have m (w : List ℕ) : (Beyond.nineAt K).1 ++ w < limit K := .cons (.cons (.rel (by decide : 2 < 3)))
  rw [Beyond.nine_raw] at a m ⊢
  exact raised_basis a (by simpa [raw] using m []) m (Beyond.fixed_nine K) (nine_space _) (peak_column _)

theorem fixedJ (K : ℕ) : ω ^ J K = J K := by
  rw [J,entry_rank (by omega : 1 ≤ K+2)];exact epsilonAbove_fixed _

theorem Basis.join (b : Basis K p) (a : Inner K q) (l : q.2 < (four p).2) : Inner K (raise p q) := by
  obtain ⟨s,x,t,y,rfl,d,k⟩ := b
  obtain ⟨u,z,rfl,_⟩ := Figure.Gate.Zero.real a.1
  rw [k.eq] at l
  obtain ⟨_,_,e,h,_,m⟩ := k.local_rank a.1.1 ((Figure.Nest.rank_lt _ _).mpr l)
  rw [e];apply Beyond.inner_of h;rw [k.rank] at m
  exact m.trans_le (epsilonAbove_le ((Beyond.inner d.1).mp d) (fixedJ K))

end R5Global.Layers.Powers
