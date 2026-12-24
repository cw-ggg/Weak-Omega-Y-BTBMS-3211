import R5WModelReviewRun

/-! Adjacent pairs of the descending enumeration on a local square. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5WLimits
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R4Forest Fusion R5WDescent R5WChoose R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OneY.PairPTO.ACA.Second.Formula
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {n : ℕ} {M : Thin.Model true (n+1) V}
  {P : Setup C M.toHeadData n K S} {g : U} {A : Raw (Tests V)}

theorem consecutive (H : HeadData V) (k : Old V) :
    ∃ f : Old V, ∀ x y, Graph.Entry (part V) f x y ↔ Graph.Entry (part V) k x y ∧
      ∀ z, Graph.Entry (part V) k x z → z ≠ y → Graph.Entry (part V) k y z := by
  let a := Formula.ex 8 (.ex 9 (.and (Graph.pair 0 8 9)
    (.all 10 (.imp (Graph.entry 6 8 10) (.imp (.neg (.eq 10 9)) (Graph.entry 6 9 10))))))
  have m : Matrix false a := .exists' _ rfl (.exists' _ rfl (.both (Pure.pair_matrix _ _ _)
    (Val.all_matrix _ (Val.imp_matrix (Pure.entry_matrix _ _ _)
      (Val.imp_matrix (.neg (.eq _ _)) (Pure.entry_matrix _ _ _))))))
  have fr : ¬ a.free false 2 := by
    have := Pure.pair_slots 0 8 9 2
    have i1 := Pure.entry_slots 6 8 10 2
    have i2 := Pure.entry_slots 6 9 10 2
    simp only [a,Formula.all,Formula.imp,free,forall_const]
    grind
  obtain ⟨f,r⟩ := H.model.separate a m fr (fun _ => k) (fun _ _ => False)
  simp (disch := decide) only [a,real_all,real_imp,Graph.pair_real,Graph.entry_real,
    Real,update_self,update_of_ne] at r
  refine ⟨f,fun x y => ?_⟩
  constructor
  · rintro ⟨u,mu,pair⟩
    obtain ⟨l,_,_,q,b⟩ := (r u).mp mu
    obtain ⟨rfl,rfl⟩ := pair.injective q
    exact ⟨⟨u,l,pair⟩,b⟩
  rintro ⟨⟨u,mu,pair⟩,b⟩
  exact ⟨u,(r u).mpr ⟨mu,x,y,pair,b⟩,pair⟩

theorem recover (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (T : Fibre M.toHeadData K S) (a : Label M.toHeadData)
    (v : Num V → Old V) (w : Eval V {nat} old v)
    (edge : OnSquares M (Edge T a))
    (step : ∀ i, Edge T a (v i) (v (A.S i)) ∧
      ∀ z, Edge T a (v i) z → z ≠ v (A.S i) → T.key z < T.key (v (A.S i))) :
    Admissible M.toHeadData v := by
  obtain ⟨b,k⟩ := R4ReverseRecursion.collect M names (fun i y => v i = y) w (fun _ => ⟨_,rfl⟩)
  have inside (i) : Mem (part V) (v i) b := by
    obtain ⟨y,m,e⟩ := k i
    exact e.symm ▸ m
  obtain ⟨s,q⟩ := edge.restrict b
  obtain ⟨f,r⟩ := consecutive M.toHeadData s
  apply of_edges names h w f
  intro i y
  rw [r]
  have next := (q _ _).mpr ⟨inside i,inside _,(step i).1⟩
  constructor
  · rintro ⟨l,c⟩
    by_contra ne
    exact ((step i).2 _ ((q _ _).mp l).2.2 (Ne.symm ne)).not_ge
      ((q _ _).mp (c _ next ne)).2.2.2.le
  rintro rfl
  refine ⟨next,fun z e ne => ?_⟩
  obtain ⟨_,mz,t⟩ := (q _ _).mp e
  exact (q _ _).mpr ⟨inside _,mz,t.1,(step i).2 _ t ne⟩

theorem settles (run : P.run g) (cuts : Cursors M.toHeadData (P.actual (view V g)))
    (t : E) (ne : Nonempty (Set.Iio t)) (many : ∀ i, i < t → ∃ j, i < j ∧ j < t)
    (x : Old V) (mx : (P.actual (view V g) t).member x) :
    let T := P.actual (view V g)
    ∃ i : Set.Iio t, ∀ j : Set.Iio t, i ≤ j →
      (T j.val).name x = (T t).name x ∧ (T j.val).key x = (T t).key x := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) P.h
  let T := P.actual (view V g)
  have finite : cuts.cut t x = ⊥ ∨ ∃ i, ∀ j, j < cuts.cut t x ↔ j ≤ i := by
    rcases P.h.pred (cuts.cut t x) with e|⟨i,q⟩
    · exact .inl e
    exact .inr ⟨i,fun j => by rw [← q,P.h.lt_succ]⟩
  have prev (j : Set.Iio t) : (T j.val).member x := by
    obtain ⟨d,c,rfl⟩ := P.picked_bad run ((P.inter run t ne x).mp mx _ j.property)
    exact (c.2.1 _).1
  obtain ⟨i,s⟩ := final_cut (cut := fun j : Set.Iio t => cuts.cut j.val x) finite
    (fun _ j le => cuts.mono _ _ _ le (prev j)) (fun j => cuts.mono _ _ _ j.property.le mx)
    (fun k l => by
      obtain ⟨u,a,b⟩ := cuts.hit _ ne many x mx k l
      exact ⟨⟨u,a⟩,b⟩)
  exact ⟨i,fun j l => cuts.read _ _ j.property.le x mx (s j l)⟩
end R5WLimits
