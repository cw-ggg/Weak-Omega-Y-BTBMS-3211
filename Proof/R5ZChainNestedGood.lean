import R5ZChainNestedHigh

/-! 首张表允许末列有同根末端之外的底父。首步之后所有保留的末端均满足直接性。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainNested
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5ZChainArms
open R5Series hiding mv
open OneY.Normalization (push)
variable {A B : Table} {h g : Addr} {r t u i j a x n k : ℕ}

theorem Sources.copy (o : Sources A) (pre : Good (A.take x)) (size : A.n = x+1)
    (q : A.Peak x h a) (d : 4 ≤ a) (n : ℕ) : Good (term q n) := by
  refine ⟨⟨o.layer.copy q d _,(term_step q size d n).goes.ordered o.ord,?_,?_⟩,?_⟩
  · intro r i j g l p b
    obtain ⟨k,t,u,v,e,c,rfl,y,z⟩ := source_back q b
    obtain ⟨r',t',f,m,w⟩ := high_back o d (tiles q n) e l c (take_bit.mp p).2
    obtain rfl := (pushMono a (k*(x-a))).injective (f.symm.trans m)
    subst r
    exact z.trans ((shiftMono a _).monotone (o.cap (unmoved d l) w y))
  · intro r i j t g l f p b
    obtain ⟨k,j',u,v,e,c,rfl,y,z⟩ := source_back q b
    obtain ⟨r',i',rfl,rfl,w⟩ := high_back o d (tiles q n) e l c (take_bit.mp p).2
    have m := o.sink (unmoved d l) ((pushMono a (k*(x-a))).lt_iff_lt.mp f) w y
    rw [m,mv,map_left (by exact ⟨trivial,Nat.zero_le _,trivial⟩ : G.Valid) (show G.size ≤ a from by change 1 ≤ a;omega)] at z
    exact z.antisymm (minG b)
  intro r t u i g l f p b;exact leaf_copy o pre d q l f p b

theorem Good.copy (o : Good A) (size : A.n = x+1) (q : A.Peak x h a) (d : 4 ≤ a) (n : ℕ) :
    Good (term q n) := o.toSources.copy (o.trim _) size q d n

open R5ZChain.HZY.Zero (root arm arm_size tip seventh)
noncomputable abbrev Z := R5ZChain.branch 0 0

theorem root_sources : Sources (board Z) := by
  refine ⟨layer_root,code_order _,?_,?_⟩
  · intro r i j g l p b
    obtain ⟨_,_,y,z⟩ := record_cover b
    have m := z.trans (under_root (l.trans (Table.lt p).le) y)
    rcases l.eq_or_lt with rfl|l
    · exact m
    exact m.trans (Addr.tip_left .sky l 1 1).le
  intro r t u i g l f p b
  have y := Table.bound b;rw [show (board Z).n = 8 from root.1] at y
  have t' := Table.lt p;have u' := Table.lt b
  obtain rfl : u = 6 := by omega
  obtain rfl : i = 7 := by omega
  rw [Z,R5Series.board,R5ZChain.board,R5ZChain.tilesAt,R5Series.term_zero] at b
  have z := (take_bit.mp b).2
  change col (R5ZChain.T 0) 7 g 6 at z
  rw [seventh,R5ZChain.clip_at] at z
  exact z.2.antisymm (minG b)

theorem root_pre : Good ((board Z).take 7) := by
  have s := root_sources
  refine ⟨⟨s.layer.trim _,s.ord.take _,?_,?_⟩,?_⟩
  · intro r i j g l u b;exact s.cap l (take_bit.mp u).2 (take_bit.mp b).2
  · intro r t u i g l d p b;exact s.sink l d (take_bit.mp p).2 (take_bit.mp b).2
  intro r t u i g l d p b
  have := (take_bit.mp p).1;have := Table.lt b;omega

theorem good_arm (n : ℕ) : Good (board (arm n)) := by
  rw [arm,R5Series.native _ root.1 root.2]
  exact root_sources.copy root_pre root.1 root.2 (by decide) _

theorem good_point (n m : ℕ) : Good (board (point n m)) := by
  rw [point,R5Series.native _ (by rw [arm_size];omega) (tip n)]
  exact (good_arm n).copy (by rw [arm_size];omega) (tip n) (by omega) m
end R5ZChainNested
