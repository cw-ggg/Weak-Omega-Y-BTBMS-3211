import R5HighBackRestrict
import R5HighUpBackground
import R5HighCutsACA

/-! 旧集在实际背景上的数值解释，以及旧极小性的逆传。 -/
set_option autoImplicit false
namespace R5HighBack
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct RankTransfer SetTree.Build.Relative
variable {K r p : ℕ} {N R O U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {C : Frame K r p N R O} {D : SetTree.Arithmetic C.test C.sets}
  {W : ℕ → N → N → Prop} {A : (N → Prop) → Prop}

/-- 传递同一个数码图。对域内元素和后继的量化均沿整个内部数域。 -/
theorem path_iff (P : Placement H W A) {L : Num V → Num V → Prop} {T : N → N → Prop}
    (edge : ∀ x y, L (P.e x) (P.e y) ↔ T x y) {a : Num V → Prop} {b : N → Prop}
    (read : ∀ i, a (P.e i) ↔ b i) :
    Descent.Path (Eliminate.relation H) L a ↔ Descent.Path W T b := by
  have entry (i x : N) : Descent.At (Eliminate.relation H) a (P.e i) (P.e x) ↔
      Descent.At W b i x := by
    unfold Descent.At
    rw [← P.e.exists_congr_right]
    simp only [read,P.agree]
  unfold Descent.Path
  rw [← P.e.forall_congr_right]
  apply forall_congr'
  intro i
  rw [← P.e.exists_congr_right]
  apply exists_congr
  intro x
  rw [entry,← P.e.forall_congr_right,← P.e.exists_congr_right]
  simp only [entry,P.e.injective.eq_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply exists_congr
  intro j
  rw [← P.e.exists_congr_right]
  simp only [P.agree,entry,edge]

/-- 限制数域的旧子集，在实际副本中的像精确表示原有旧实数。 -/
theorem real_iff (G : Copy H C D) (a : Num V → Prop) :
    OldReals H a ↔ ∃ s : SetTree.Obj D, s ∈ Set.range G.j ∧
      (∀ z, SetTree.mem z s → SetTree.mem z (SetTree.omega D)) ∧
      ∀ i, SetTree.mem (SetTree.num D i) s ↔ a (G.e i) := by
  constructor
  · rintro ⟨s,sub,read⟩
    refine ⟨G.j s,⟨s,rfl⟩,?_,fun i => ?_⟩
    · intro z m
      obtain ⟨x,rfl⟩ := G.down z s m
      rw [← G.omega,G.faithful]
      exact sub _ ((G.faithful _ _).mp m)
    rw [← G.num,G.faithful,read]
  rintro ⟨_,⟨s,rfl⟩,sub,read⟩
  refine ⟨s,fun x m => ?_,fun z => ?_⟩
  · rw [← G.faithful,G.omega]
    exact sub _ ((G.faithful _ _).mpr m)
  obtain ⟨i,rfl⟩ := G.e.surjective z
  rw [← G.faithful,G.num,read]

theorem toSets (G : Copy H C D) {a : Num V → Prop} (ha : OldReals H a) :
    C.sets (fun x => a (G.e x)) := by
  obtain ⟨s,_,_,e⟩ := (real_iff G a).mp ha
  exact (SetTree.encodes D _).mp ⟨s,e⟩

variable [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O] {S : Signature K r p}

/-- 用相同的实际副本双向传递。反向只用旧实数可由背景集合表示。 -/
theorem copy_iff (g : Good C S) (G : Copy H C D) (d : Option ℕ) (t : ℕ) :
    Induct C.sets (Declared.padded C.test d t) ↔
      OldMinima H (Declared.padded (Eliminate.relation H) d t) := by
  refine ⟨?_,(G.placement g).liftOld d t⟩
  rintro ti a ha ⟨x,hx⟩
  obtain ⟨i,rfl⟩ := G.e.surjective x
  obtain ⟨j,hj,minimal⟩ := Readback.minima g.base ti _ (toSets G ha) ⟨i,hx⟩
  refine ⟨G.e j,hj,?_⟩
  intro y l
  obtain ⟨k,rfl⟩ := G.e.surjective y
  exact minimal k (((G.placement g).padded d t k j).mp l)

/-- 实际 `oldClass` 在两个背景都有这个等价式。 -/
theorem oldClass_iff (g : Good C S) (D : SetTree.Arithmetic C.test C.sets) (Q : Declared.Order) :
    let H := (R5HighUp.oldClass g D).head g
    Induct C.sets (Declared.padded C.test Q.dom Q.rel) ↔
      ¬ ∃ a, OldReals H a ∧ Descent.Path (Eliminate.relation H)
        (Descent.restrict (Eliminate.relation H) Q.dom Q.rel) a := by
  intro H
  exact (copy_iff g ((R5HighUp.oldClass g D).inside g) Q.dom Q.rel).trans
    (oldMinima_iff_noPath H Q.dom Q.rel)

#print axioms path_iff
#print axioms real_iff
#print axioms toSets
#print axioms copy_iff
#print axioms oldClass_iff
end R5HighBack
