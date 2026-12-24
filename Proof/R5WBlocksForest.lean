import R5WBlocksAligned
import R5WHistoryGraphs

/-! Assemble the exterior rows and transfer their computed order to a
choice of linear keys for closed records. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WBlocks
open R5WInternal R5WCode OneY.PairPTO.ACA Second Formula Function R5WDescent R5WRead R5WSeed
open OmegaY.PTO.Gap Thin Reduct Classical R5KProgram R4Forest HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {m : Nat} {D : Decoder m} {T : BitTest (good m)} (d : Num V → Num V)

/-- An arithmetic test becomes a pure old formula on the old numerals. -/
theorem rule (names : BareRun.Named H) {P : Raw.Pred} (a : Raw.PRPred P) :
    ∃ Q : Old V → Old V → Prop, Nonempty (Rule V Q) ∧ ∀ x y,
      Q (OldInduction.old H x) (OldInduction.old H y) ↔ P R (R.pair x y) := by
  obtain ⟨c,_,h⟩ := a
  let f := BareRun.formula (indexOf c)
  refine ⟨f.eval (part V) (NatPlus.wObj H),⟨f.form 7 0 5,f.small ..,?_,
    fun _ => NatPlus.wObj H,?_⟩,?_⟩
  · intro i l; have := f.slots 7 0 5 i l; omega
  · intro σ e; rw [f.read,e _ le_rfl]
  exact fun x y => (names.ok _ x y).trans ((R.test _ _ _).trans (h R _))

variable [LinearOrder K] {J : Type} (C : Table (Old V) Unit K J)

def Realizes (H : HeadData V) (D : Decoder m) (key : Old V → K) :=
  ∀ n i u j, i < total R (d n) → j < total R (d u) →
    (key (kid H R d n i) < key (kid H R d u j) ↔
      OuterLT R D (recAt R (d n) i) (recAt R (d u) j))

theorem forest (names : BareRun.Named H) (c : Certified D T)
    (ok : ∀ i, Marked R D (d i)) (w : ∀ i, Decreasing R D (d i))
    (cmp : Realizes R d H D C.key) :
    ∃ F : Forest H D d C, F.len = total R ∘ d ∧ F.kid = kid H R d := by
  have lt (i j : Num V) : (letI := numOrder H; i < j) ↔ i < j :=
    (num_lt names i j).symm.trans (Iff.of_eq (congrFun (congrFun R.less i) j))
  obtain ⟨g⟩ := roots.grid len R names (len_pr Raw.PR.id)
  have eqb := (outer_pr D Raw.PR.id.left Raw.PR.id.right).neg.and
    (outer_pr D Raw.PR.id.right Raw.PR.id.left).neg
  obtain ⟨q,⟨form⟩,same⟩ := rule R names eqb
  refine ⟨⟨g.row ∘ d,total R ∘ d,kid H R d,g.rel,g.rule,fun i => g.read (d i),
    fun i => g.dom (d i),?_,q,form,?_,?_,?_⟩,rfl,rfl⟩
  · intro n j a
    exact (g.exactAt _ _ _).mpr ⟨(lt _ _).mp a,rfl⟩
  · intro n u j hn hu
    have a := (lt _ _).mp hn
    have b := (lt _ _).mp hu
    have e := same (recAt R (d n) j) (recAt R (d u) j)
    simp only [R.left_pair,R.right_pair] at e
    exact e.trans (by rw [← cmp n j u j a b,← cmp u j n j b a]; exact
      ⟨fun t => le_antisymm (not_lt.mp t.2) (not_lt.mp t.1),fun t => ⟨t.not_lt,t.symm.not_lt⟩⟩)
  · intro n i j l a
    have h : j < total R (d n) := (lt _ _).mp a
    have ij : i ≤ j := le_of_not_gt fun e => (@not_lt_of_ge _ (numOrder H).toPreorder _ _ l) ((lt _ _).mpr e)
    rcases ij.eq_or_lt with rfl|e
    · exact le_rfl
    obtain ⟨li,pi,ei⟩ := roots.pos_spec R len (x := d n) (e.trans h)
    obtain ⟨lj,pj,ej⟩ := roots.pos_spec R len (x := d n) h
    have r : start R (d n) i < start R (d n) j := by
      by_contra! t
      exact e.not_ge (ej.symm.trans_le ((roots.mono R _ t).trans_eq ei))
    exact le_of_not_gt fun less => w n _ li _ lj r pi pj ((cmp n i n j (e.trans h) h).mp less)
  intro n u edge
  obtain ⟨j,a,p,f⟩ := first_marked R c (ok u) (ok n)
    ((c.edge R ((marked c R _).mpr (ok u)) ((marked c R _).mpr (ok n))).mp edge)
  refine ⟨j,(lt _ _).mpr a,?_,?_⟩
  · intro k b
    obtain ⟨l,h,e⟩ := p k ((lt _ _).mp b)
    refine ⟨(lt _ _).mpr l,(lt _ _).mpr h,le_antisymm ?_ ?_⟩
    · exact le_of_not_gt fun s => equal_not_lt R D h l e ((cmp u k n k h l).mp s)
    exact le_of_not_gt fun s => equal_not_lt R D l h
      ⟨fun i => (e.1 i).symm,fun i t => (e.2 i ((e.1 i).mpr t)).symm⟩ ((cmp n k u k l h).mp s)
  intro h
  have t := (lt _ _).mp h
  exact (cmp u j n j t a).mpr (outer_first R (c R _ (ok u).1).1 t a (f t))

def pool (H : HeadData V) (key : Old V → K) (p : Ranking H) : Table (Old V) Unit K (O H) :=
  ⟨member H R d,fun _ => (),key,p.size⟩

/-- Only the behaviour on pairs of closed numerical records matters. -/
def NumeralTest (H : HeadData V) (rel : Old V → Old V → Prop) :=
  ∃ P : Raw.Pred, Raw.PRPred P ∧ ∀ x y, member H R d (OldInduction.old H x) →
    member H R d (OldInduction.old H y) → (P R (R.pair x y) ↔ rel (OldInduction.old H x)
      (OldInduction.old H y))

theorem test_closed (names : BareRun.Named H) {rel : Old V → Old V → Prop}
    (t : NumeralTest R d H rel) : Nonempty (OnClosed V (member H R d) rel) := by
  obtain ⟨_,a,e⟩ := t
  obtain ⟨q,⟨f⟩,s⟩ := rule R names a
  refine ⟨q,f,?_⟩
  intro x y mx my
  obtain ⟨_,i,_,_,rfl⟩ := id mx
  obtain ⟨_,j,_,_,rfl⟩ := id my
  exact (s i j).trans (e _ _ mx my)

theorem input (names : BareRun.Named H) (c : Certified D T)
    (ok : ∀ i, Marked R D (d i)) (w : ∀ i, Decreasing R D (d i))
    (key : Old V → K) (p : Ranking H) (cmp : Realizes R d H D key)
    (less : NumeralTest R d H (fun x y => key y < key x))
    (order : NumeralTest R d H (fun x y => p.rank x ≤ p.rank y)) :
    Nonempty (Input H D d (pool R d H key p) p) := by
  obtain ⟨F,l,a⟩ := forest R d (pool R d H key p) names c ok w cmp
  refine ⟨(addresses H R d names).some,(test_closed R d names less).some,
    (test_closed R d names order).some,p.sizeFirst,F,?_⟩
  intro i j h
  rw [a]
  rw [l] at h
  apply cover
  exact (congrFun (congrFun R.less j) _).mp ((num_lt names _ _).mpr h)
end
end R5WBlocks
