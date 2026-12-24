import R5WBlocksPath

/-! Exact old support for the closed pool, including inner columns in
attached heights. The address serves as its own sparse row index. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WBlocks
open R5WInternal R5WCode OneY.PairPTO.ACA Second Formula Function R5WDescent R5WRead R5WSeed
open OmegaY.PTO.Gap Thin Reduct Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : Nat → U → U → Prop} (H : HeadData V)
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V)) (d : Num V → Num V)

def member (y : Old V) := ∃ i z, R.left z = d i ∧ Occurs R z ∧ y = OldInduction.old H z

theorem addresses (names : BareRun.Named H) : Nonempty (Addresses H d (member H R d)) := by
  obtain ⟨e,_,a⟩ := occurs_pr.pre Raw.PR.id.left
  obtain ⟨f,_,b⟩ := Raw.PR.id
  let v := indexOf e
  let c := Raw.runIndex f
  have read (z) : Tests V v z z ↔ Occurs R z := by
    refine (R.test e _ _).trans ((a R _).trans ?_)
    simp only [R.left_pair]
  have ind (z j) : Tests V c z j ↔ j = z := (R.graph _ _ _).trans (R.run_iff (b R z))
  let o := OldInduction.old H
  choose row rows using fun i => make H v c (o (d i))
  refine ⟨row,RowsAt H v c,(form H v c).some,?_,?_⟩
  · intro i y
    exact ⟨fun h => Image.ext H.model fun p => (rows i p).trans (h p).symm,fun e => e ▸ rows i⟩
  intro y
  constructor
  · rintro ⟨i,z,l,h,rfl⟩
    obtain ⟨p,t⟩ := Image.pair H.model (o z) (o z)
    refine ⟨i,z,p,(rows i p).mpr ?_,t⟩
    exact ⟨_,_,NatPlus.mem H z,NatPlus.mem H z,t,
      (names.ok _ z (d i)).mpr ((R.fst_graph _ _).mpr l.symm),
      (names.ok _ _ _).mpr ((read z).mpr h),(names.ok _ _ _).mpr ((ind z z).mpr rfl)⟩
  rintro ⟨i,j,p,m,t⟩
  obtain ⟨k,z,mk,mz,g,u,h,_⟩ := (rows i p).mp m
  obtain ⟨r,rfl⟩ := NatPlus.numbers H _ mz
  exact ⟨i,r,((R.fst_graph _ _).mp ((names.ok _ r (d i)).mp u)).symm,
    (read r).mp ((names.ok _ _ _).mp h),(t.injective g).2⟩

def kid (i j : Num V) := OldInduction.old H (roots.record R len (d i) j)

theorem cover (i j : Num V) (h : j < total R (d i)) : member H R d (kid H R d i j) := by
  obtain ⟨l,p,_⟩ := roots.pos_spec R len (x := d i) h
  refine ⟨i,roots.record R len (d i) j,R.left_pair _ _,.inl ?_,rfl⟩
  rw [Scan.record,R.left_pair,R.right_pair]
  exact ⟨l,.inl ((sees_iff R _ _).mp p)⟩

theorem interior_mem (i : Num V) {n u j : Num V} (p : R.zero < n) (w : Walk R (d i) u n)
    (c : Closed R (R.left (node R u n)) j) :
    ∃ v, member H R d (OldInduction.old H (R.pair (d i) (R.pair (d i) (R.pair n (R.pair v j))))) ∧
      (∀ k < n, node R v k = node R u k) ∧ R.left (node R v n) = R.left (node R u n) := by
  obtain ⟨v,e,t⟩ := interior_of_walk R p w c
  refine ⟨v,⟨i,_,?_,?_,rfl⟩,t⟩
  · rw [R.left_pair]
  simp only [Occurs,R.left_pair,R.right_pair]
  exact .inr ⟨trivial,e⟩
end
end R5WBlocks
