import R5ZFeeForestTransport
/-! 每棵直接树的内料移号给出试写整份晚根绝对报价移号。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {q d f m i u v x y n : ℕ} {g h : Addr}
    {γ β ν : Type} [LinearOrder ν] [OrderBot ν] {P Q : Parts γ β ν}
local notation "μ" => push q d
variable (w : Window A B q d g) (a : A.n = q+d+1)
    (s : Anchors A) (o : A.Ordered) (p : 2 ≤ q) (e : publicRow ≤ g) (pub : publicAt A q)
include w a s o p e pub

theorem scan_late (z : Place A m u v) (k : q ≤ m) (l : u < x) (c : Carries A P Q m u v d) :
    rankBundle (unrank B (μ m))
      (scan Q (rel B (μ m) (v+d)) (u+d) (v+d) (roots B (u+d) (x+d) (v+d))) =
    rankBundle μ (rankBundle (unrank A m) (scan P (rel A m v) u v (roots A u x v))) := by
  have b := z.block.bound
  have m0 := z.before
  rw [expand_scan,expand_scan,rank_scan,rankTag_push,roots_later w (by omega) (by omega) l]
  apply scan_move
  · intro i r
    obtain ⟨t,v',_⟩ := roots_mem.mp r
    have f := z.old (l.trans_le t) v'
    rw [absName,absName,show i+d-1=i-1+d by omega]
    apply number_moved w s o p e pub k (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)]
  intro i r
  obtain ⟨_,v',D⟩ := roots_mem.mp r
  exact (fields_map _ _).mpr (c D v')

theorem Later.fills (r : Returns A) (c : Later A P Q q d) : Fills A B q d (fill A P) (fill B Q) := by
  intro f m h u v i y l t b k
  have j : Copy A f m h u v := ⟨y,t,b⟩
  have z := r.place s o j.site
  have m0 := z.before
  have f0 : f ≤ q+d := by have := Table.bound y.last.paid.1;omega
  have n := y.direct.2 ((below_shift w.slide l (Nat.lt_succ_of_le f0)).mp (w.site l f0))
  obtain ⟨i0,i1⟩ := body_first k
  have v0 := z.block.bound
  have b0 : u+1 < v := by omega
  rw [z.start b0 _,Option.some.injEq] at k
  subst i
  have h : Direct A u (u+1) := ⟨(z.block.span _).mpr ⟨Nat.lt_succ_self _,i1⟩,
    fun ⦃_⦄ t => Nat.lt_succ_iff.mp t.left⟩
  have S := scan_late w a s o p e pub z n (Nat.lt_succ_self _) (c j l)
  have M := scan_late w a s o p e pub z n (by omega : u < u+1+1) (c j l)
  have d0 := (FeeStar.direct w.slide (by omega) (by omega) u).mpr h
  rw [push_right (n.trans m0.le)] at d0
  rw [roots_first d0 (by omega),roots_first h i1,scan_step,scan_step] at S
  rw [Nat.add_right_comm (u+1) 1 d] at M
  refine ⟨congrArg (fun y => (ofLex y).2) S,fun ne => ?_⟩
  have f := c j l h i1
  obtain ⟨k,y⟩ := Option.isSome_iff_exists.mp ne
  rw [absName,y,Fields] at f
  exact ⟨f.1,f.2,congrArg (fun y => (ofLex y).1) M⟩

theorem Later.quote [LinearOrder β] [OrderBot β] (b : B.n = q+d+d+1)
    (r : Returns A) (c : Later A P Q q d) (y : Issuer A f m h) (l : q < f)
    (t : after A f < limit f m h) :
    absoluteQuote B (quoteBody B (fill B Q)) (f+d) (μ m) =
      PacketMap.packet q d (absoluteQuote A (quoteBody A (fill A P)) f m) :=
  (c.fills w a s o p e pub r).quote w a b s o p e pub y l t
end
end R5Z.Fee.Pieces.Forest
