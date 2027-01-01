import R5ZFeeTreeStack
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Series.Figure.Affine (num)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q f m i j u v k : ℕ} {h g H : Addr} {σ : Atlas}
variable {x y d n : ℕ}
open OY.Projection

abbrev Header := PublicHead Word Word Word

def headAt (A : Table) := publicHead (fees original A) A (priceStop A)

/-- 公用、次行与最低行同父、其余实笔均为该父的裸额。 -/
def Bare (A : Table) := ∀ ⦃i⦄, 2 < i → i < A.n → A publicRow 2 i ∧ ∃ m n,
    Direct A m i ∧ A secondRow m i ∧ parents A i = List.replicate (n+3) m ∧
    rankedFees (fees original A) A (priceStop A) i = List.replicate (n+1) (mark (positionOf A m) (pureFee 0))

theorem depth_succ (d : Direct A m i) : depth A i = depth A m + 1 := by
  have z : path A i = path A m ++ [m] := by
    have t (i) : (path A i).Pairwise (· < ·) := List.pairwise_lt_range.filter _
    apply List.Pairwise.eq_of_mem_iff (t _)
      (List.pairwise_append.mpr ⟨t _,by simp,fun _ h _ e => by
        obtain rfl := List.mem_singleton.mp e;exact (mem_path.mp h).left⟩)
    intro j
    rw [mem_path,List.mem_append,mem_path,List.mem_singleton]
    constructor
    · intro v
      rcases (d.2 v).lt_or_eq with a|rfl
      · exact .inl (v.chain d.1 a)
      exact .inr rfl
    exact fun e => e.elim (fun h => h.trans d.1) (fun w => w.symm ▸ d.1)
  simp only [depth,z,List.length_append,List.length_singleton]

theorem depth_position (s : Anchors A) (o : A.Ordered) (h : Bare A) (z : 2 ≤ i) (l : i < A.n) :
    depth A i = positionOf A i + 2 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases z.eq_or_lt with rfl|u
    · have d : Direct A 1 2 := ⟨⟨_,s.second.bit⟩,fun ⦃_⦄ k => by have := k.left;omega⟩
      have e : Direct A 0 1 := ⟨⟨_,s.first.bit⟩,fun ⦃_⦄ k => by have := k.left;omega⟩
      rw [depth_succ d,depth_succ e,positionOf,path_root];rfl
    obtain ⟨a,m,n,d,b,_⟩ := h u l
    have v := d.1.left
    have y : Pays (col A i) secondRow m := ⟨b,fun ⦃_⦄ k => d.2 ⟨_,k⟩⟩
    rw [depth_succ d,ih m v (d.2 ⟨_,a⟩) (v.trans l),positionOf,positionOf,(s.chain o a y).2,
      List.length_append,List.length_singleton]

def bareHead (m n : ℕ) : Header := toLex (2*m+1,List.replicate (n+1) (mark m (pureFee 0)))

theorem bare_shape (s : Anchors A) (o : A.Ordered) (h : Bare A) (z : 2 < i) (l : i < A.n) :
    ∃ m n, levels A i = List.replicate (n+3) (m+2) ∧ headAt A i = bareHead m n := by
  obtain ⟨a,m,n,d,b,v,w⟩ := h z l
  have y : Pays (col A i) secondRow m := ⟨b,fun ⦃_⦄ k => d.2 ⟨_,k⟩⟩
  have k := depth_position s o h (d.2 ⟨_,a⟩) (d.1.left.trans l)
  refine ⟨positionOf A m,n,?_,?_⟩
  · rw [levels,v,List.map_replicate,k]
  rw [headAt,publicHead,w,publicTag,positionOf,(s.chain o a y).2,List.length_append,List.length_singleton,
    Nat.add_sub_cancel];rfl

theorem bare_step {a b c d : ℕ}
    (l : List.replicate (a+3) (c+2) < List.replicate (b+3) (d+2)) : bareHead c a < bareHead d b := by
  rcases List.lt_iff_exists.mp l with ⟨p,t⟩|⟨i,_,_,_,u⟩
  · simp only [List.length_replicate] at t
    have e := List.getElem_of_eq p (show 0 < (List.replicate (a+3) (c+2)).length by simp)
    rw [List.getElem_take,List.getElem_replicate,List.getElem_replicate] at e
    obtain rfl : c = d := by omega
    apply Prod.Lex.right
    apply List.lt_iff_exists.mpr
    apply Or.inl
    simp only [List.length_replicate,List.take_replicate,min_eq_left (by omega : a+1 ≤ b+1)]
    exact ⟨trivial,by omega⟩
  rw [List.getElem_replicate,List.getElem_replicate] at u
  exact Prod.Lex.left _ _ (by omega)

theorem bare_reflects (s : Anchors A) (o : A.Ordered) (h : Bare A) : Reflects A (headAt A) := by
  intro i j a b c d
  obtain ⟨m,n,u,v⟩ := bare_shape s o h a b
  obtain ⟨k,r,w,t⟩ := bare_shape s o h c d
  rw [u,v,w,t]
  refine ⟨?_,bare_step⟩
  intro e
  rw [List.replicate_inj] at e
  obtain rfl : n = r := by omega
  obtain rfl : m = k := by omega
  rfl

theorem bare_order (s : Anchors A) (o : A.Ordered) (h : Bare A) (a : Siblings A (headAt A)) : TreeOrder A :=
  stacked o (fun _ p k => ⟨_,(h p k).1⟩) (bare_reflects s o h) a

variable {w : Expr} {d : ℕ}

theorem bare_review (head : w.val.take 3 = [1,2,4]) (f : FirstFrom (code w) 2 q d j)
    (top : SlotMax (code w) (q+d) q g) (fee : secondRow < g) (p : publicAt (code w) q)
    (h : Bare (code w)) (a : Siblings (code w) (headAt (code w))) : Review w q d j g :=
  review head f top fee p (scan_iff.mpr (bare_order (relative head) (code_order _) h a))
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
