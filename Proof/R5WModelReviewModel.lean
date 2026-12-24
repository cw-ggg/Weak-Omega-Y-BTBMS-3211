import R5WHistoryGraphs
import R5WSeed

/-! All arithmetic operations are pinned by the common relational tests. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5WModelReview
open R5WInternal R5WCode R5WHistory R5KProgram OneY.PairPTO.ACA
open OmegaY.PTO.Gap Thin Reduct R5WDescent BoundedDef Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {m k : ℕ} {D : Decoder m} {T : BitTest (good m)} {Q : Extra m}

theorem raw_unique {X : Type} {W : ℕ → X → X → Prop} (A B : Raw W) : A = B := by
  have left : A.left = B.left := funext fun x =>
    (B.fst_graph x _).mp ((A.fst_graph _ _).mpr rfl)
  have right : A.right = B.right := funext fun x =>
    (B.snd_graph x _).mp ((A.snd_graph _ _).mpr rfl)
  have pair : A.pair = B.pair := by
    funext x y
    have e := A.pair_unpair (B.pair x y)
    rwa [left,right,B.left_pair,B.right_pair] at e
  have kit : A.toKit = B.toKit := by
    have eq : ∀ a b : Kit X, a.zero = b.zero → a.S = b.S → a.pair = b.pair → a.left = b.left →
        a.right = b.right → a.lookup = b.lookup → a.run = b.run → a = b := by
      rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩
      simp only [Kit.mk.injEq]
      exact fun a b c d e f g => ⟨a,b,c,d,e,f,g⟩
    exact eq _ _ ((B.zero_graph A.zero _).mp ((A.zero_graph _ _).mpr rfl))
      (funext fun x => (B.succ_graph x _).mp ((A.succ_graph _ _).mpr rfl)) pair left right
      (funext fun x => (B.lookup_graph x _).mp ((A.lookup_graph _ _).mpr rfl))
      (funext fun c => funext fun x => funext fun y => propext
        ((A.graph c x y).symm.trans (B.graph c x y)))
  cases A; cases B; simpa only [Raw.mk.injEq] using kit

theorem shared (names : BareRun.Named H) :
    letI := numOrder H
    ∃ (_ : Zero (Num V)) (R : RawModel (Tests V)), KeyDecode.Numbers R.toRaw ∧ NatPlus.Mixed H R.toRaw := by
  obtain ⟨l,z,⟨R⟩⟩ := named_arithmetic names
  have eq : l = numOrder H := by
    apply LinearOrder.ext_lt
    exact fun i j => (congrFun (congrFun R.less i) j).to_iff.symm.trans (num_lt names i j)
  subst l
  letI := numOrder H
  obtain ⟨A,h,_,mix,_⟩ := names.arithmetic
  rw [raw_unique A R.toRaw] at h mix
  exact ⟨z,R,h,mix⟩

section
variable [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))

/-- Agreement with one old comparison graph on the marked domain. -/
theorem old_compare (names : BareRun.Named H) (c : Certified D T) :
    ∃ g : Old V, ∀ x y, Marked R D x → Marked R D y →
      (Graph.Entry (part V) g (OldInduction.old H x) (OldInduction.old H y) ↔ Earlier R x y) := by
  let t := indexOf D.compare.program
  obtain ⟨g,p⟩ := TestGraphs.relation H.model (BareRun.formula t) (NatPlus.wObj H)
  refine ⟨g,fun x y a b => ?_⟩
  rw [p,and_iff_right (NatPlus.mem H x),and_iff_right (NatPlus.mem H y),names.ok t x y]
  exact core_pair R D (c R x a.1).1 (c R y b.1).1

structure Column (H : HeadData V) (D : Decoder m) (Q : Extra m) (d h : Num V → Num V) : Prop where
  words : Admissible H (OldInduction.old H ∘ d)
  marks : ∀ i, Marked R D (d i)
  lower : ∀ i j, i < j → D.lower (Tests V) (d j) (d i)
  earlier : ∀ i j, i < j → Earlier R (d j) (d i)
  lengths : Admissible H (OldInduction.old H ∘ len R ∘ d)
  cells : R5WRead.NumGraph V (fun z => get R (R.left z) (R.right z))
  book : Book R H D Q d h
end

theorem replace (names : BareRun.Named H) (c : Certified D T) (lin : D.Linear) (ver : Verified D Q)
    {f : Num V → Num V} (computed : Calc H {nat} f) (inside : ∀ i, D.vertex (Tests V) (f i))
    (desc : letI := numOrder H; ∀ i j, i < j → D.lower (Tests V) (f j) (f i)) :
    letI := numOrder H
    ∃ (_ : Zero (Num V)) (R : RawModel (Tests V)) (d h : Num V → Num V),
      KeyDecode.Numbers R.toRaw ∧ NatPlus.Mixed H R.toRaw ∧ Column R H D Q d h := by
  letI := numOrder H
  obtain ⟨z,R,a,b⟩ := shared names
  obtain ⟨d,ad,v,l⟩ := R5WSeed.old_words lin names computed inside desc
  have marks i := (marked c R _).mp (v i)
  obtain ⟨hist,B⟩ := histories R names c ver ad marks
  obtain ⟨lengths,cells⟩ := arrays_old R names ad
  exact ⟨z,R,d,hist,a,b,ad,marks,l,fun i j lt => (c.edge R (v j) (v i)).mp (l i j lt),
    lengths,cells,B⟩

/-- Keep the original real and the exact column it codes, separately from the
reconstructed old word and history graphs, in the same naming expansion. -/
theorem from_real (c : Certified D T) (lin : D.Linear) (ver : Verified D Q)
    (M : Thin.Model true k V) (N : Thin.Model true k (TestExtension.extend M.toHeadData))
    (names : BareRun.Named N.toHeadData) {B : Num V → Prop} (real : Reals V B)
    (path : Descent.Path (Eliminate.relation M.toHeadData) (D.lower (Eliminate.relation M.toHeadData)) B) :
    let W := TestExtension.extend M.toHeadData
    letI := numOrder N.toHeadData
    ∃ (f : Num W → Num W) (_ : Zero (Num W)) (R : RawModel (Tests W)) (d h : Num W → Num W),
      Calc N.toHeadData {nat} f ∧ (∀ i y, Descent.At (Tests W) B i y ↔ f i = y) ∧
      (∀ i, Marked R D (f i)) ∧ (∀ i j, i < j → Earlier R (f j) (f i)) ∧
      KeyDecode.Numbers R.toRaw ∧ NatPlus.Mixed N.toHeadData R.toRaw ∧ Column R N.toHeadData D Q d h := by
  letI := numOrder N.toHeadData
  obtain ⟨f,w,read,v,l⟩ := R5WCodeReview.read_same lin M N names real path
  obtain ⟨z,R,d,h,num,mix,col⟩ := replace names c lin ver w v l
  exact ⟨f,z,R,d,h,w,read,fun i => (marked c R _).mp (v i),
    fun i j lt => (c.edge R (v j) (v i)).mp (l i j lt),num,mix,col⟩
end R5WModelReview
