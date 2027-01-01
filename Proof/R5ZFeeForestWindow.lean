import R5ZFeeForestActual
/-! 原表只检验优先次序未排除的短返回，试写只检验早于局部许可的根。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces.Forest
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
noncomputable section
variable {A B : Table} {q d n j : ℕ} {g h : Addr} {word u v : Expr} {test : ℕ → ℕ → ℕ → Prop}

/-- 只检查两个实际同胞根，截到后树出口。 -/
structure CheckAt (A : Table) (test : ℕ → ℕ → ℕ → Prop) : Prop where
  copies : ∀ ⦃f m h x y u v i⦄, Copy A f m h x y → Copy A f m h u v → x < u →
    i+(u-x) < v → test x (u-x) i → ¬ A.Over x (u-x) i
  siblings : ∀ ⦃m u v x i j k⦄, Site A m u v → Direct A u x → x < i → Direct A u i →
    RootRange A (records A i) i j → j ≤ v → records A x = records A i →
    k+(i-x) < j → test x (i-x) k → ¬ A.Over x (i-x) k

theorem CheckAt.done (k : CheckAt A test) (f : ∀ ⦃x d i⦄, A.Over x d i → test x d i) : Returns A where
  outside := fun ⦃_ _ _ _ _ _ _⦄ a b l _ y h => k.copies a b l y (f h) h
  inside := fun ⦃_ _ _ _ _ _⦄ a b l c p t e _ y h => k.siblings a b l c p t e y (f h) h

theorem CheckAt.earlier (k : CheckAt A (fun x _ _ => x < q)) (f : Local A q) : Returns A :=
  k.done (fun ⦃_ _ _⦄ t => lt_of_not_ge fun y => f y t)

structure Early (A B : Table) (q d : ℕ) : Prop where
  first : CheckAt A (fun x _ _ => x < q)
  second : CheckAt B (fun x _ _ => x < q+d)
  firstNames : Inactive A
  secondNames : Inactive B
  before : BeforeLocal B (q+d)
  across : 5 < q → CrossingFill A B q ((left q d).fill A) ((right q d).fill B)

theorem Early.trial (e : Early A B q d) (p : Local A q) (r : Local B (q+d)) : Trial A B q d :=
  ⟨e.first.earlier p,e.second.earlier r,e.firstNames,e.secondNames,e.before,e.across⟩

theorem actual_joint (first : First (code word) q d j) (top : SlotMax (code word) (q+d) q g)
    (fee : secondRow < g) (head : word.val.take 3 = [1,2,4]) (use : publicAt (code word) q)
    (c : CheckAt (code word) (Pending q d j)) (e : Inactive (code word)) (w : Short (code word) q d j)
    (pay : DueOld (code word) q (q+d) → Route (fees original (code word)) (code word) q (q+d)) :
    Actual (code word) original ∧
    (∀ stop, RankedHigh (fees original (code word)) (code word) stop q d) ∧
    ∃ (u v : Expr) (n : ℕ), ActualTrial word u v q d j g n ∧
      (Early (code u) (code v) q d →
        Actual (code u) (left q d) ∧ Actual (code v) (right q d) ∧
        QuoteTrial (code u) (code v) q d g (quoteBody (code u) ((left q d).fill (code u)))
          (quoteBody (code v) ((right q d).fill (code v))) (priceStop (code u)) (priceStop (code v)) ∧
        HeadTrial (code u) (code v) q d (fees (left q d) (code u)) (fees (right q d) (code v))
          (priceStop (code u)) (priceStop (code v))) := by
  have f := c.done (fun ⦃_ _ _⦄ t => pending_over first t)
  obtain ⟨x,u,v,n,h,b⟩ := joint first top fee head use f e w pay
  obtain ⟨o0,u0,v0⟩ := anchored q d ((relative head).at_public (code_order _) top.bit fee).2
  refine ⟨actual o0 (code_order _) (relative head) f e,x,u,v,n,h,?_⟩
  intro y
  have t := y.trial h.left h.right
  exact ⟨actual u0 (code_order _) h.start t.first t.firstNames,
    actual v0 (code_order _) h.finish t.second t.secondNames,
    trial_quote h t first top fee head,b t⟩
end
end R5Z.Fee.Pieces.Forest
