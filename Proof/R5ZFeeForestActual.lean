import R5ZFeeForestInner
/-! 回到实际报价中的每个直接孩子，检查内头及低片的递归来源。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {u v m i j x y z k n q d : ℕ} {σ : Atlas}

theorem Place.low (p : Place A m u v) (o : A.Ordered) (r : Direct A u i) (l : i < v) :
    Kids A u false i v (rows A i v) := by
  apply (partition_aux o p.block r.1.left l.le (fun _ => r)).make le_rfl (fun ⦃_ _⦄ _ b => build o b)
  intro x t
  obtain ⟨_,e,f⟩ := roots_mem.mp t
  exact iff_of_false (fun ⟨_,h,g⟩ => g.not_ge (p.weak f.1.left e p.before.le le_rfl h)) (by decide)

/-- 直接核查生成的 `Fill` 内容，含相对名解到实号以后的实际根和尾。 -/
def Actual (A : Table) (σ : Atlas) :=
  ∀ ⦃m u v i⦄, Site A m u v → Direct A u i → i < v →
    let t := σ.fill A m u v i
    Kids A u false i v (rows A i v) ∧
    match absName A m v i with
    | none => t.tail = weak A u i v ∧ moveWord 2 (u-2) t.tail = rows A i v
    | some n => ∃ j ≤ v, RootRange A (records A i) i j ∧
        ∃ z H D, Kids A i true (i+1) z H ∧ Kids A i false z j D ∧
          t.core = rename (σ.coding u i (n/2)) (records A i :: H) ∧
          t.low = rename (σ.coding u i (n/2)) D

theorem actual (a : Anchored σ) (o : A.Ordered) (s : Anchors A) (c : Returns A) (e : Inactive A) :
    Actual A σ := by
  intro m u v i h r l
  have p := c.marked s o e h
  refine ⟨p.low o r l,?_⟩
  cases k : absName A m v i with
  | none =>
    have n : rel A m v i = none := by
      unfold absName at k
      rw [← expand_body,Option.map_eq_none_iff] at k
      exact k
    have t : (σ.fill A m u v i).tail = weak A u i v := by rw [Atlas.fill,fill];simp only [n];rfl
    have y := (p.thin o r l k).thick s o le_rfl (p.base.trans p.before.le) 0
    rw [Nat.add_zero,run_zero] at y
    exact ⟨t,by rw [t];exact y⟩
  | some n =>
    obtain ⟨j,b,w⟩ := find_root o p.block r.1.left l
    obtain ⟨z,H,D,h0,d0,r0⟩ := (p.stem r w b k).inner o a
    exact ⟨j,b,w,z,H,D,h0,d0,congrArg (fun y => (ofLex y).1) r0,congrArg (fun y => (ofLex y).2) r0⟩

theorem actual_review (a : Anchored σ) (o : A.Ordered) (s : Anchors A) (c : Returns A)
    (e : Inactive A) (l : 2 ≤ q) (w : Short A q d j) :
    Actual A σ ∧ BodyReview A q d j (σ.fill A) ∧ PriceSource A (quoteBody A (σ.fill A)) :=
  ⟨actual a o s c e,σ.review c s o e l w,σ.source c s o e⟩
end
end R5Z.Fee.Pieces.Forest
