import R5WBranchesFields
import R5WBodiesGraph

/-! An old graph of the actual children, with the last local index
replaced while preserving all earlier columns and all height slots. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WBranches
open R5WCode R5WInternal R5WBlocks R5WPool OneY.PairPTO.ACA Second Formula Function
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WSeed R5WDescent R5WRead
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))

def Slot (H : HeadData V) (a c r : Nat) (x i y : Old V) :=
  let w := NatPlus.wObj H
  let test := fun k => (BareRun.formula k).eval (part V) w
  Mem (part V) i w ∧ Mem (part V) y w ∧ ∃ z, Mem (part V) z w ∧
    test Raw.fstIndex z x ∧ test a z z ∧ test c z i ∧ test r z y

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem cell (H : HeadData V) (a c r : Nat) : Nonempty (R5WBodies.Cell V (Slot H a c r)) := by
  let f := BareRun.formula
  let q := Formula.and (bel 0 7) (.and (bel 5 7) (bounded 8 7
    (.and ((f Raw.fstIndex).form 7 8 6) (.and ((f a).form 7 8 8)
      (.and ((f c).form 7 8 0) ((f r).form 7 8 5))))))
  have m : Matrix false q := .both (.mem _ _) (.both (.mem _ _) (.bd _ _ (by decide)
    (.both ((f _).small ..) (.both ((f _).small ..) (.both ((f _).small ..) ((f _).small ..))))))
  have fr (i) (h : q.free false i) : i = 0 ∨ i = 5 ∨ 6 ≤ i := by
    have l := (f Raw.fstIndex).slots 7 8 6 i
    have u := (f a).slots 7 8 8 i
    have v := (f c).slots 7 8 0 i
    have w := (f r).slots 7 8 5 i
    simp only [q,bounded,bel,free] at h
    grind
  refine ⟨q,m,fr,fun _ => NatPlus.wObj H,?_⟩
  intro σ h
  simp (disch := decide) only [q,Real,bel,bounded,Slot,Mem,(f Raw.fstIndex).read,(f a).read,
    (f c).read,(f r).read,update_self,update_of_ne,h 7 (by decide)]
  rfl

abbrev child (H : HeadData V) (x j : Num V) := numeral H (replace R x (pos R x j))

structure Grid (H : HeadData V) where
  row : Num V → Old V
  rel : Old V → Old V → Prop
  rule : Rule V rel
  read : ∀ x y, rel (numeral H x) y ↔ row x = y
  dom : ∀ x, Graph.OnDomain (part V) (row x) (numeral H (count R x))
  atCell : ∀ x j, j < count R x → At H (row x) j (child R H x j)

theorem grid (names : BareRun.Named H) : Nonempty (Grid R H) := by
  obtain ⟨a,c,t⟩ := scan.material width width_pr
  obtain ⟨r,_,val⟩ := replace_pr
  obtain ⟨f⟩ := cell H a c (Raw.runIndex r)
  have ord (i j : Num V) : i < j ↔ Mem (part V) (numeral H i) (numeral H j) := by
    rw [← congrFun (congrFun R.less i) j];exact num_lt names i j
  have spell (x : Num V) (i y) : Slot H a c (Raw.runIndex r) (numeral H x) i y ↔
      ∃ j, Mem (part V) (numeral H j) (numeral H (count R x)) ∧ i = numeral H j ∧ y = child R H x j := by
    constructor
    · rintro ⟨m,n,z,k,l,g,w,h⟩
      obtain ⟨j,rfl⟩ := NatPlus.numbers H _ m
      obtain ⟨u,rfl⟩ := NatPlus.numbers H _ n
      obtain ⟨b,rfl⟩ := NatPlus.numbers H _ k
      have fst := (R.fst_graph _ _).mp ((names.ok Raw.fstIndex b x).mp l)
      obtain ⟨p,v⟩ := (t R b j).1.mp ((names.ok a b b).mp g)
      have eq := (t R b j).2.mp ((names.ok c b j).mp w)
      have rep := (R.run_iff (val R b)).mp ((R.graph _ _ _).mp ((names.ok _ b u).mp h))
      have seen : scan.sees R (R.left b) (R.right b) := by rw [Scan.sees,R.pair_unpair];exact v
      have co : j = scan.count R (R.left b) (R.right b) := by rw [Scan.count,R.pair_unpair];exact eq
      subst x; rw [co]
      refine ⟨_,(ord _ _).mp (scan.strict R seen p),rfl,?_⟩
      unfold child pos
      rw [scan.invert R width p seen,rep]
    rintro ⟨j,h,rfl,rfl⟩
    have l := (ord _ _).mpr h
    obtain ⟨p,e,k⟩ := scan.pos_spec R width (x := x) l
    let z := R.pair x (pos R x j)
    have a1 : R.left z = x := R.left_pair _ _
    have a2 : R.right z = pos R x j := R.right_pair _ _
    refine ⟨NatPlus.mem H _,NatPlus.mem H _,_,NatPlus.mem H z,
      (names.ok _ z x).mpr ((R.fst_graph _ _).mpr a1.symm),
      (names.ok _ z z).mpr ((t R z j).1.mpr ⟨by rw [a1,a2];exact p,e⟩),
      (names.ok _ z j).mpr ((t R z j).2.mpr k.symm),?_⟩
    apply (names.ok _ z _).mpr
    simp only [R.graph,R.run_iff (val R z),a1,a2]
  choose row s using fun x => f.build (H := H) (n := count R x) (kid := child R H x) (spell x)
  exact ⟨row,_,f.form.some,fun x y => ⟨R5WBodies.written_unique H (s x).1,
    fun e => e ▸ (s x).1⟩,fun x => (s x).2.1,fun x j l => (s x).2.2 j ((ord _ _).mp l)⟩
end
end R5WBranches
