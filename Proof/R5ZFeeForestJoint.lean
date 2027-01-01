import R5ZFeeForestAcross
/-! 同时在原表、实际升一词、真实虚拟表上装配收费低片。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
noncomputable section
variable {A B : Table} {q d n j : ℕ} {g h : Addr} {word u v : Expr}

/-- 只剩副列和片内的有限返回、非公用旧父的局部形状、早根的返回与跨界。 -/
structure Trial (A B : Table) (q d : ℕ) : Prop where
  first : Returns A
  second : Returns B
  firstNames : Inactive A
  secondNames : Inactive B
  before : BeforeLocal B (q+d)
  across : 5 < q → CrossingFill A B q ((left q d).fill A) ((right q d).fill B)

theorem Trial.bodies (t : Trial A B q d) (w : Window A B q d g) (a : A.n = q+d+1)
    (b : B.n = q+d+d+1) (s : Anchors A) (o : A.Ordered) (p : 2 ≤ q) (e : publicRow ≤ g)
    (pub : publicAt A q) (last : records B (q+d) ≤ records A (q+d)) :
    TrialBodies A B q d ((left q d).fill A) ((right q d).fill B) := by
  have s' := s.same w.same (p.trans_lt w.last.earlier)
  have x := (left q d).input q d t.first s o t.firstNames
  have y := (right q d).input q d t.second s' w.ord t.secondNames
  exact ⟨x.sorted s o,y.sorted s' w.ord,y.siblings s' w.ord,t.before,
    (trial_common w o s t.first t.firstNames last).shared w.same s o t.first,t.across,
    (trial_later w a b o s t.first t.firstNames p).fills w a s o p e pub t.first⟩

def fees (σ : Atlas) (A : Table) := reading A (σ.fill A)

theorem Atlas.source (σ : Atlas) (c : Returns A) (s : Anchors A) (o : A.Ordered) (e : Inactive A) :
    PriceSource A (quoteBody A (σ.fill A)) := ((σ.input 2 0 c s o e).sorted s o).source o

theorem trial_quote (k : ActualTrial word u v q d j g n) (t : Trial (code u) (code v) q d)
    (first : First (code word) q d j) (top : SlotMax (code word) (q+d) q g)
    (fee : secondRow < g) (head : word.val.take 3 = [1,2,4]) :
    QuoteTrial (code u) (code v) q d g (quoteBody (code u) ((left q d).fill (code u)))
      (quoteBody (code v) ((right q d).fill (code v))) (priceStop (code u)) (priceStop (code v)) := by
  obtain ⟨e,p⟩ := (relative head).at_public (code_order _) top.bit fee
  obtain ⟨_,_,w,_⟩ := k.certificate
  have b := t.bodies k.window k.width k.width' k.start (code_order _) p e k.here (virtual_smaller w).le
  exact b.quote k.window w k.width k.width' k.start (code_order _) k.left k.here e first k.same (code_order _) top.bit

theorem joint (first : First (code word) q d j) (top : SlotMax (code word) (q+d) q g)
    (fee : secondRow < g) (head : word.val.take 3 = [1,2,4]) (use : publicAt (code word) q)
    (c : Returns (code word)) (e : Inactive (code word)) (w : Short (code word) q d j)
    (pay : DueOld (code word) q (q+d) → Route (fees original (code word)) (code word) q (q+d)) :
    (∀ stop, RankedHigh (fees original (code word)) (code word) stop q d) ∧
    ∃ (u v : Expr) (n : ℕ), ActualTrial word u v q d j g n ∧
      (Trial (code u) (code v) q d →
        HeadTrial (code u) (code v) q d (fees (left q d) (code u)) (fees (right q d) (code v))
          (priceStop (code u)) (priceStop (code v))) := by
  obtain ⟨z,p⟩ := (relative head).at_public (code_order _) top.bit fee
  have k := original.review c (relative head) (code_order _) e p w
  obtain ⟨r,u,v,n,a,b⟩ := joint_bodies first top fee head use k pay
  refine ⟨r,u,v,n,a,fun t => b _ _ ?_⟩
  obtain ⟨_,_,y,_⟩ := a.certificate
  exact t.bodies a.window a.width a.width' a.start (code_order _) p z a.here (virtual_smaller y).le
end
end R5Z.Fee.Pieces.Forest
