import R5ZFeeSignalVisible
/-! 两份真实试写中的当前组，分别读取相同的内部低片和新增的末尾空片。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A B : Table} {q d x i u v m f y : ℕ} {g h : Addr} {L : List (ℕ × ℕ)} {s : Symbol}

theorem Replicas.range (p : Replicas A s y L x) (a : (u,v) ∈ L) : RootRange A s u v ∧ v ≤ x := by
  induction p with
  | nil => contradiction
  | cons b r ih =>
    rcases List.mem_cons.mp a with e|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e;exact ⟨b,(r.end_le b.bound).1⟩
    exact ih e

namespace Pieces
variable {γ β ν : Type} [LinearOrder ν] [OrderBot ν] {D E : Fill γ β ν}

def blank (γ β ν : Type) [LinearOrder ν] [OrderBot ν] : Bundle γ β ν := toLex ([],⊥)

theorem read_blank (A : Table) (stop : ℕ → ℕ) (D : Fill γ β ν) (m u : ℕ) :
    readBundle A stop D m (u,u+1) = blank γ β ν := by
  simp only [readBundle,bodySites,Nat.sub_self];rfl

theorem gather_extra (V : List (Bundle γ β ν)) : gather (V ++ [blank γ β ν]) = extra (gather V) := by
  induction V with
  | nil => rfl
  | cons a V ih =>
    obtain ⟨⟨L,e⟩,rfl⟩ := toLex.surjective a
    rw [List.cons_append]
    cases L with
    | nil =>
      change toLex ([],e::(V ++ [blank γ β ν]).map (fun t => (ofLex t).2)) = _
      rw [List.map_append];rfl
    | cons z V' =>
      change toLex (toLex (z,toLex (V',e)) :: (ofLex (gather (V ++ [blank γ β ν]))).1,
        (ofLex (gather (V ++ [blank γ β ν]))).2) = _
      rw [ih];rfl

/-- 共同前缀内原有副列的真正递归内容。准许两表在末界及其后有任意不同。 -/
def SharedFills (A : Table) (q d : ℕ) (D E : Fill γ β ν) :=
  ∀ ⦃f m h u v⦄, Issuer A f m h → after A f < limit f m h → (u,v) ∈ rawRanges A f m h →
    v ≤ q+d → u+1 < v → EqualFill A D E m u v

theorem SharedFills.before (k : SharedFills A q d D E) (s0 : A.Same B (q+d)) (o : A.Ordered)
    (p : Issuer A f m h) (a : after A f < limit f m h) (j : (u,v) ∈ rawRanges A f m h) (l : v ≤ q+d)
    (r : u+1 < v → records A (u+1) < signal u m) :
    readBundle A (priceStop A) D m (u,v) = readBundle B (priceStop B) E m (u,v) := by
  have y := ((raw_ranges o a).range j).1
  have z := ((mirror_iff p).mp y.starts).choose_spec.1
  apply read_before s0 (p.direct.1.left.trans z.direct.1.left) l
  intro n
  obtain ⟨_,b⟩ := (y.span _).mpr ⟨Nat.lt_succ_self _,n⟩
  exact ⟨Table.lower b (Table.dest z.lowChild.bit) (ground_le (Table.valid b)),r n,k p a j l n⟩
end Pieces
end
end R5Z.Fee
