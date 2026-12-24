import R5WBlocksGraph

/-! Exact old graph, finite domain, inverse position and entry formula. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WBlocks
open R5WInternal R5WCode OneY.PairPTO.ACA Second Formula Function R5WDescent R5WRead
open OmegaY.PTO.Gap Thin Reduct Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
namespace Scan
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  (A : Scan) (b : Raw.Func)

def size (x : N) := A.count R x (b R x)

def pos (x j : N) := if h : j < A.size R b x then (A.choose_index R h).choose else b R x

theorem pos_spec {x j : N} (h : j < A.size R b x) : A.pos R b x j < b R x ∧
    A.sees R x (A.pos R b x j) ∧ A.count R x (A.pos R b x j) = j := by
  rw [pos,dif_pos h]; exact (A.choose_index R h).choose_spec

theorem invert {x i : N} (l : i < b R x) (v : A.sees R x i) :
    A.pos R b x (A.count R x i) = i := by
  obtain ⟨_,q,e⟩ := A.pos_spec R b (x := x) (A.strict R v l)
  exact A.unique R q v e

def record (x j : N) := R.pair x (A.pos R b x j)

theorem material (hb : Raw.PR b) : ∃ a c : Nat, ∀ {M : Type} [LinearOrder M] [Zero M]
    {Y : Nat → M → M → Prop} (B : RawModel Y) (z j : M),
    (Y a z z ↔ B.right z < b B (B.left z) ∧ A.hit B z) ∧
    (Y c z j ↔ j = A.countFn B z) := by
  obtain ⟨d,_,q⟩ := ((Raw.PR.id.right.lt (hb.comp Raw.PR.id.left)).and A.test).pre Raw.PR.id.left
  obtain ⟨f,_,k⟩ := A.count_pr
  refine ⟨indexOf d,Raw.runIndex f,?_⟩
  intro M _ _ Y B z j
  rw [B.test,← show B.one = B.S B.zero from rfl,q,B.graph,B.run_iff (k B z)]
  simp only [B.left_pair,iff_self,and_self]

variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (B : RawModel (Tests V))

structure Grid (H : HeadData V) (B : RawModel (Tests V)) (A : Scan) (b : Raw.Func) where
  row : Num V → Old V
  rel : Old V → Old V → Prop
  rule : Rule V rel
  read : ∀ x y, rel (OldInduction.old H x) y ↔ row x = y
  dom : ∀ x, Graph.OnDomain (part V) (row x) (OldInduction.old H (A.size B b x))
  exactAt : ∀ x j y, R5WDescent.At H (row x) j y ↔ j < A.size B b x ∧
    y = OldInduction.old H (A.record B b x j)

theorem grid (names : BareRun.Named H) (hb : Raw.PR b) : Nonempty (Grid H B A b) := by
  obtain ⟨a,c,read⟩ := A.material b hb
  let o := OldInduction.old H
  choose row rows using fun x => make H a c (o x)
  have eq (x p) : Mem (part V) p (row x) ↔ ∃ j, j < A.size B b x ∧
      Graph.Pair (part V) p (o j) (o (A.record B b x j)) := by
    rw [rows]
    constructor
    · rintro ⟨j,z,m,n,t,l,r,k⟩
      obtain ⟨i,rfl⟩ := NatPlus.numbers H _ m
      obtain ⟨u,rfl⟩ := NatPlus.numbers H _ n
      obtain ⟨v,w,rfl⟩ : ∃ v w, B.pair v w = u := ⟨_,_,B.pair_unpair u⟩
      have left := (B.fst_graph _ _).mp ((names.ok Raw.fstIndex _ x).mp l)
      rw [B.left_pair] at left
      subst v
      obtain ⟨q,e⟩ := (read B _ i).1.mp ((names.ok a _ _).mp r)
      rw [B.left_pair,B.right_pair] at q
      have s : A.sees B x w := e
      have g : i = A.count B x w := (read B _ _).2.mp ((names.ok c _ _).mp k)
      subst i
      exact ⟨_,A.strict B s q,by rw [record,A.invert B b q s]; exact t⟩
    rintro ⟨j,l,t⟩
    obtain ⟨q,e,k⟩ := A.pos_spec B b l
    let z := A.record B b x j
    have u : B.left z = x := B.left_pair _ _
    have v : B.right z = A.pos B b x j := B.right_pair _ _
    exact ⟨_,_,NatPlus.mem H j,NatPlus.mem H z,t,
      (names.ok _ z x).mpr ((B.fst_graph _ _).mpr u.symm),
      (names.ok a z z).mpr ((read B z j).1.mpr ⟨by rw [v,u]; exact q,e⟩),
      (names.ok c z j).mpr ((read B z j).2.mpr k.symm)⟩
  have entries (x j y) : R5WDescent.At H (row x) j y ↔ j < A.size B b x ∧
      y = o (A.record B b x j) := by
    constructor
    · rintro ⟨p,m,t⟩
      obtain ⟨i,l,g⟩ := (eq x p).mp m
      obtain ⟨e,f⟩ := t.injective g
      obtain rfl := OldInduction.old_inj H e
      exact ⟨l,f⟩
    rintro ⟨l,rfl⟩
    obtain ⟨p,t⟩ := Image.pair H.model (o j) (o (A.record B b x j))
    exact ⟨_,(eq x p).mpr ⟨_,l,t⟩,t⟩
  have ord (i j : Num V) : i < j ↔ Mem (part V) (o i) (o j) := by
    rw [← congrFun (congrFun B.less i) j]
    exact num_lt names i j
  refine ⟨row,RowsAt H a c,(form H a c).some,?_,?_,entries⟩
  · intro x y
    exact ⟨fun v => Image.ext H.model fun p => (rows x p).trans (v p).symm,
      fun e => e ▸ rows x⟩
  intro x
  constructor
  · intro p m
    obtain ⟨j,l,t⟩ := (eq _ _).mp m
    exact ⟨_,_,(ord _ _).mp l,t⟩
  intro y u
  let j : Num V := ⟨y.val,OldInduction.down H _ _ u⟩
  exact ⟨_,(entries x j _).mpr ⟨(ord _ _).mpr u,rfl⟩,fun z v => ((entries x j z).mp v).2⟩
end Scan
end
end R5WBlocks
