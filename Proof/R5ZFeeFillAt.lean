import R5ZFeeBodySites
/-! 一次真实去根读取。若走普通尾，绝不要求递归树的数据。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {q d x i u v m f : ℕ} {g h : Addr}
    {γ β ν : Type} {D E : Fill γ β ν}
local notation "μ" => push q d

def FilledAt (A B : Table) (q d m : ℕ) (D E : Fill γ β ν) (u v i : ℕ) :=
  let a := D m u v i
  let b := E (push q d m) (u+d) (v+d) (i+d)
  b.tail = a.tail ∧ ((bodyNumber A m (i-1) v).isSome → b.core = a.core ∧ b.low = a.low ∧
    b.more.map (rankTree (unrank B (push q d m))) = (a.more.map (rankTree (unrank A m))).map (rankTree (push q d)))

def Fills (A B : Table) (q d : ℕ) (D E : Fill γ β ν) :=
  ∀ ⦃f m h u v i⦄, Issuer A f m h → q < f → after A f < limit f m h → (u,v) ∈ rawRanges A f m h →
    (bodySites A (priceStop A) u v).head? = some i → FilledAt A B q d m D E u v i

theorem rank_content (σ : ℕ → ℕ) (a : Contents γ β ν) (t : Option ℕ) :
    rankBundle σ (hasBody a t) = hasBody (γ:=γ) ⟨a.core,a.low,a.more.map (rankTree σ),a.tail⟩ (t.map (rankTag σ)) := by
  cases t <;> rfl

theorem rankTag_push (q d : ℕ) : rankTag (push q d) = push (2*q) (2*d) := by
  funext i;unfold rankTag push;split <;> split <;> omega

theorem FilledAt.read (t : FilledAt A B q d m D E u v i)
    (n : bodyNumber B (μ m) (i+d-1) (v+d) = (bodyNumber A m (i-1) v).map (push (2*q) (2*d))) :
    rankBundle (unrank B (μ m)) (hasBody (E (μ m) (u+d) (v+d) (i+d)) (bodyTag B (μ m) (i+d-1) (v+d))) =
      rankBundle (μ) (rankBundle (unrank A m) (hasBody (D m u v i) (bodyTag A m (i-1) v))) := by
  rw [rank_content,expand_body,n,rank_content (unrank A m),expand_body,rank_content,rankTag_push]
  obtain ⟨a,b⟩ := t
  cases y : bodyNumber A m (i-1) v with
  | none => simp only [Option.map_none,hasBody,a]
  | some j =>
    obtain ⟨c,l,z⟩ := b (by rw [y];rfl)
    rw [a,c,l,z]

theorem body_first (e : (bodySites A (priceStop A) u v).head? = some i) : u < i ∧ i < v := by
  obtain ⟨_,r⟩ := List.head?_eq_some_iff.mp e
  have t := (List.mem_filter.mp (show i ∈ bodySites A (priceStop A) u v by rw [r];simp)).1
  have a := List.mem_range'_1.mp t;omega
end
end R5Z.Fee.Pieces
