import R5ZChainRank
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

open OneY.Normalization (push)
variable {a d : ℕ}

/-- 插入段对新段仅贡献最低行。 -/
def Quiet (B : Table) (a d : ℕ) := ∀ ⦃h i j⦄, a ≤ i → i < a+d → a+d ≤ j → B h i j → h = G

namespace Quiet
variable (q : Quiet B a d)
include q

theorem source (p : B h i (push a d j)) (g : G < h) : ∃ t, i = push a d t := by
  rcases lt_or_ge i a with l|l
  · exact ⟨i,(push_left l).symm⟩
  have k : a+d ≤ i := by
    rcases no_gap a d j with w|w
    · have := Table.lt p;omega
    exact le_of_not_gt fun z => g.ne' (q l z w p)
  exact ⟨i-d,by rw [push_right (by omega)];omega⟩

theorem old (l : 0 < a) (p : Loc B (push a d i) h) : ∃ t, h = Addr.map (push a d) t := by
  induction h generalizing i with
  | sky => exact ⟨.sky,rfl⟩
  | tip P j k ih =>
    have y : ∃ t, j = push a d t := by
      rcases (Gmin p).eq_or_lt with f|g
      ·
        have e : j = 0 := (congrArg Addr.q f).symm
        exact ⟨0,e.trans (push_left l).symm⟩
      rcases p.atCol with e|⟨Q,m,y,_⟩
      · exact q.source e g
      exact ⟨i,(Addr.tip.inj y).2.1⟩
    obtain ⟨t,rfl⟩ := y
    rcases p.prefix with rfl|e
    · exact ⟨.tip .sky t k,rfl⟩
    obtain ⟨h,rfl⟩ := ih (dest e)
    exact ⟨.tip h t k,rfl⟩

def move (a d : ℕ) (p : Bit) : Bit := (p.1.map (push a d),push a d p.2)

omit q in
theorem move_inj (a d : ℕ) : Function.Injective (move a d) := by
  rintro ⟨h,i⟩ ⟨g,j⟩ p
  exact Prod.ext ((shiftMono a d).injective (congrArg Prod.fst p))
    ((pushMono a d).injective (congrArg Prod.snd p))

theorem high (l : 0 < a) (s : Slide A B a d n) (z : j < n) (g : G ≤ h) :
    (pieces (col B (push a d j))).filter (fun p => h.map (push a d) < p.1) =
    ((pieces (col A j)).filter (fun p => h < p.1)).image (move a d) := by
  ext ⟨t,i⟩
  rw [Finset.mem_filter,pieces_iff (B.fits _),Finset.mem_image]
  constructor
  · rintro ⟨p,b⟩
    have y : G < t := ((show G.map (push a d) = G from map_left
      (Loc.head 0 0 A).valid l).symm.trans_le ((shiftMono a d).monotone g)).trans_lt b
    obtain ⟨x,rfl⟩ := q.source p y
    obtain ⟨u,rfl⟩ := q.old l (loc p)
    exact ⟨(u,x),Finset.mem_filter.mpr ⟨(pieces_iff (A.fits _)).mpr (s.reflect z p),
      (shiftMono a d).lt_iff_lt.mp b⟩,rfl⟩
  rintro ⟨⟨t',i'⟩,p,e⟩;rw [← e]
  obtain ⟨b,y⟩ := Finset.mem_filter.mp p
  exact ⟨s.carry z ((pieces_iff (A.fits _)).mp b),(shiftMono a d) y⟩

theorem invariant (l : 0 < a) (s : Slide A B a d n) (u : Law A W n) (v : Law B W m)
    (z : j < n) (b : push a d j < m) (y : G ≤ h) :
    W (h.map (push a d),push a d j) = W (h,j) := by
  induction j using Nat.strong_induction_on generalizing h with
  | h j ih =>
    rw [v b,u z,q.high l s z y,Finset.sum_image (move_inj _ _).injOn]
    congr 1
    refine Finset.sum_congr rfl ?_
    rintro ⟨t,i⟩ p
    obtain ⟨r,k⟩ := Finset.mem_filter.mp p
    have o : i < j := Table.lt ((pieces_iff (A.fits _)).mp r)
    exact ih _ o (o.trans z) (((pushMono a d) o).trans b) (y.trans (le_of_lt k))
end Quiet

theorem low_next (w : Law A W n) (y : i < n) (p : A G i (i+1)) :
    floorFee A W (i+1) G = fee W (col A i) + 1 := by
  have o : (pieces (col A (i+1))).filter (fun p => p.1 ≤ G) =
      insert (G,i) ((pieces (col A i)).filter (fun p => p.1 ≤ G)) := by
    ext ⟨t,j⟩
    simp only [Finset.mem_filter,Finset.mem_insert,Prod.mk.injEq,
      pieces_iff (A.fits _),col]
    constructor
    · rintro ⟨q,k⟩
      rcases (Nat.le_of_lt_succ (Table.lt q)).eq_or_lt with e|l
      · exact .inl ⟨le_antisymm k (minG q),e⟩
      exact .inr ⟨(Table.branch p l k).mp q,k⟩
    rintro (⟨rfl,rfl⟩|⟨q,k⟩)
    · exact ⟨p,le_rfl⟩
    exact ⟨Table.trans q p k,k⟩
  have u : (G,i) ∉ ((pieces (col A i)).filter (fun p => p.1 ≤ G)) := fun b =>
    lt_irrefl _ (Table.lt ((pieces_iff (A.fits _)).mp (Finset.mem_filter.mp b).1))
  rw [← split_fee w y G,floorFee,floorFee,o,Finset.sum_insert u,add_comm]

theorem successive (w : Law A W n) (y : i+1 < n) (p : A G i (i+1)) :
    fee W (col A (i+1)) = fee W (col A i) + W (G,i+1) := by
  have a := split_fee w y G
  rw [low_next w (by omega) p] at a;omega
end
end R5ZChain
