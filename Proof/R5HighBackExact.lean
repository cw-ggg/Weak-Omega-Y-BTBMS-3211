import R5HighBackTall

/-! 无旧终词降列的逆向。一个准许降列确定一族非空、无极小的历史码。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5HighBack
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Geo
open Thin Reduct RankTransfer SetTree.Build.Relative R5HighUp R5WCode
variable {K r p : ℕ} {N R O : Type}
  {C : Frame K r p N R O} {D : SetTree.Arithmetic C.test C.sets}

/-- 读词图上的严格比较蕴含码比较，标准真数句不涉及降列。 -/
noncomputable def compareLift (k n : ℕ) : Formula :=
  .imp (.and (.rel (Raw.runIndex (decoderFor k).output) 0 2)
    (.and (.rel (Raw.runIndex (decoderFor k).output) 1 3)
      (.rel (indexOf (decoderFor k).compare.program) 2 3))) (.rel (restricted k n).rel 0 1)

theorem lift_truth (k n : ℕ) : numberTruth (compareLift k n) := by
  have fo : (compareLift k n).firstOrder := by
    simp only [compareLift,Formula.imp,Formula.firstOrder,and_self]
  refine ⟨fo,fun ρ => ?_⟩
  apply (Formula.forget_real _ fo standard (fun _ => True) (fun _ => False) ρ (fun _ _ => False)).mp
  rw [compareLift,Formula.real_imp]
  simp only [Formula.Real,Raw.standard_run,(decoderFor k).graph.eval,Part.mem_some_iff,
    (decoderFor k).compare.std]
  rintro ⟨x,y,t⟩
  change standard (history k).rel _ _
  rw [(history k).spec.rel]
  left
  simpa only [x,y,physical,precedes,Denumerable.ofNat_encode] using t

variable [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O] {S : Signature K r p}

omit [Nonempty N] in
theorem lift_edge (g : Good C S) (k n : ℕ) {i j x y : N}
    (a : C.test (Raw.runIndex (decoderFor k).output) i x)
    (b : C.test (Raw.runIndex (decoderFor k).output) j y)
    (l : C.test (indexOf (decoderFor k).compare.program) x y) :
    C.test (restricted k n).rel i j := by
  let v : Val N R O := ⟨fun z => match z with
    | 0 => i | 1 => j | 2 => x | _ => y,
    fun _ => Classical.arbitrary R,fun _ => Classical.arbitrary O⟩
  have h := (C.numbers g.n _ v).mp (g.truth _ (lift_truth k n) v)
  rw [compareLift,Formula.real_imp] at h
  exact h ⟨a,b,l⟩

/-- 任意准许图上的严格终词降列都与历史序的补齐归纳矛盾。 -/
theorem noPath (g : Good C S) (k n : ℕ)
    (ti : Induct C.sets (Declared.padded C.test (restricted k n).dom (restricted k n).rel))
    {a : N → Prop} (ha : C.sets a) (path : Descent.Path C.test (falls k n C.test) a) : False := by
  let m := g.base
  obtain ⟨T,ord,z,s,u,_⟩ := m.pa
  obtain ⟨ord',zero',M,eq⟩ := RawModel.of_raw T ord z s u (m.ti_with ha)
  have ad : Ad M.M a := by rw [Ad,eq]; exact Definable.predicate C.test a
  let ran := fun x => ∃ i, Descent.At C.test a i x
  have seen : Ad M.M ran := by
    apply M.M.ex (p:=fun x i => Descent.At C.test a i x)
    intro f b hf hb
    exact (ad.subst (hb.pair hf)).of_eq fun i => (Descent.read M _ _ _).symm
  let live := fun i => Descent.inside C.test (restricted k n).dom i ∧
    ∃ x, C.test (Raw.runIndex (decoderFor k).output) i x ∧ ran x
  have l : Ad M.M live := by
    refine (M.relation (indexOf (test k n).program) M.M.idFn M.M.idFn).and ?_
    exact M.M.ex (p:=fun i x => C.test (Raw.runIndex (decoderFor k).output) i x ∧ ran x)
      (fun hf hx => (M.relation _ hf hx).and (seen.subst hx))
  rw [Ad,eq] at l
  obtain ⟨x,hx,_,_,_,_,_,_,⟨i,di,ix⟩,_⟩ := path M.zero
  obtain ⟨j,⟨dj,y,jy,b,by'⟩,least⟩ := Readback.minima m ti live (m.closed ha l)
    ⟨i,di,x,ix,M.zero,hx⟩
  obtain ⟨v,_,unique,c,w,_,cw,⟨q,dq,qw⟩,_,lt⟩ := path b
  obtain rfl := unique _ by'
  exact least q ((Declared.within dq dj).mpr (lift_edge g k n qw jy lt)) ⟨dq,w,qw,c,cw⟩

/-- 任何实际副本均可用，既无需从背景取任意实数的旧迹，也无需外部良基。 -/
theorem falling_exact (g : Good C S) {U : Type} {V : ℕ → U → U → Prop}
    {H : HeadData V} (G : Copy H C D) (k n : ℕ) :
    Induct C.sets (Declared.padded C.test (restricted k n).dom (restricted k n).rel) ↔
      ¬ Falling H k n := by
  refine ⟨?_,oldBack (G.placement g) k n⟩
  rintro ti ⟨a,ha,path⟩
  let P := G.placement g
  exact noPath g k n ti (toSets G ha)
    ((path_iff P (falls_iff P k n) (a:=a) (b:=fun x => a (G.e x)) (fun _ => Iff.rfl)).mp path)

theorem tall_exact (g : Good C S) (h : Tall D) (k n : ℕ) :
    Induct C.sets (Declared.padded C.test (restricted k n).dom (restricted k n).rel) ↔
      ¬ ∃ s : SetTree.Obj D, SetTree.Build.L s ∧
        (∀ z, SetTree.mem z s → SetTree.mem z (SetTree.omega D)) ∧
        Descent.Path C.test (falls k n C.test) (fun i => SetTree.mem (SetTree.num D i) s) :=
  (falling_exact g ((oldClass g D).inside g) k n).trans (not_congr (falling_iff g h k n))

/-- 存在性绝对。未声称给定的任意准许图本身是构造集。 -/
theorem constructible_iff (g : Good C S) (h : Tall D) (k n : ℕ) :
    (∃ a, C.sets a ∧ Descent.Path C.test (falls k n C.test) a) ↔
      ∃ s : SetTree.Obj D, SetTree.Build.L s ∧
        (∀ z, SetTree.mem z s → SetTree.mem z (SetTree.omega D)) ∧
        Descent.Path C.test (falls k n C.test) (fun i => SetTree.mem (SetTree.num D i) s) := by
  constructor
  · rintro ⟨a,ha,path⟩
    by_contra no
    exact noPath g k n ((tall_exact g h k n).mpr no) ha path
  rintro ⟨s,_,_,path⟩
  exact ⟨_,SetTree.to_real s,path⟩

#print axioms compareLift
#print axioms lift_truth
#print axioms lift_edge
#print axioms noPath
#print axioms falling_exact
#print axioms tall_exact
#print axioms constructible_iff
end R5HighBack
