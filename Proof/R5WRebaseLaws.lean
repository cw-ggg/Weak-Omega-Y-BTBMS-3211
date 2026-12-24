import R5WRebaseAudit
import R5WFreezeRows

/-! Transfer from a single checked history to every actual pair of mothers, including
those reached by later same-layer issues. No bound on the issue or the depth. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WRebase
open R5WCode R5WInternal R5WBlocks R5WPool R5WBranches R5WHistory OneY.PairPTO.ACA Second
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WDescent Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {m : Nat} {D : Decoder m} {Q : Extra m}
section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {d : N → N} {x y : N}

def Covered (d : N → N) (x : N) :=
  col R x < len R (word R x) ∧ ∃ i, d i ≠ R.zero ∧ Seen R (d i) (base R x) (word R x)

theorem Covered.step (p : Covered R d x) (s : R5WFreeze.Step R x y) : Covered R d y := by
  have w : word R y = word R x := by rw [R5WBranches.word,s.2.2.1,layer,site,R.left_pair,R.left_pair]
  have b : base R y = base R x := by rw [R5WBranches.base,s.2.2.1,bottom,site,R.left_pair,R.right_pair]
  exact ⟨by rw [w];exact s.2.1,by rw [w,b];exact p.2⟩

structure Laws (D : Decoder m) (d : N → N) : Prop where
  weak : ∀ x f B, Covered R d x → Cap R x f B → Weak R D x f B
  split : ∀ x f y g B, Covered R d x → Covered R d y → Cap R x f B → Cap R y g B →
    Split R D x f y g B
end

variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {d h : Num V → Num V} {x y f g B : Num V}

theorem of_pool (s : Source R D d) (w : InPool R d x) : Covered R d x := by
  obtain ⟨n,e,o⟩ := w
  have p := (s.marked n).2.1
  have t := root R p (s.inspect n) e o
  have small : R.zero < d n := ((zero_le R _).trans_lt t.closed.1).trans_le
    ((p.1 _ t.bound).1.trans t.bound)
  exact ⟨t.closed.1,n,small.ne',t.listed⟩

theorem available (b : Book R H D Q d h) (p : Covered R d x) (a : Cap R x f B) :
    ∃ l, ∀ u, l ≤ u → B < R.S u ∧ R.pair x f < R.S u ∧ Ready R m u B (R.pair x f) := by
  obtain ⟨c,n,ne,s⟩ := p
  refine ⟨max B (max (R.pair x f) (h n)),fun u l => ?_⟩
  rw [max_le_iff,max_le_iff] at l
  refine ⟨(lt_next R).mpr l.1,(lt_next R).mpr l.2.1,?_⟩
  rw [Ready,R.left_pair,R.right_pair]
  refine ⟨⟨c,h n,(lt_next R).mpr l.2.2,?_⟩,a⟩
  have eq : R5WMixedRows.terminal R m (h n) = d n := (b.finish n).2
  rw [eq];exact ⟨ne,s⟩

theorem laws (names : BareRun.Named H) (b : Book R H D Q d h)
    (ad : Admissible H (OldInduction.old H ∘ d)) (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (ok : ∀ n, (audit D).check R (d n)) : Laws R D d := by
  constructor
  · intro x f B p a
    obtain ⟨l,t⟩ := available R b p a
    obtain ⟨n,r⟩ := R5WMixedRows.unbounded R names ad fall l
    obtain ⟨u,v,w⟩ := t _ r
    simpa only [R.left_pair,R.right_pair] using (ok n _ u _ v w).1
  intro x f y g B p q a c
  obtain ⟨l,t⟩ := available R b p a
  obtain ⟨k,s⟩ := available R b q c
  obtain ⟨n,r⟩ := R5WMixedRows.unbounded R names ad fall (max l k)
  obtain ⟨u,v,w⟩ := t _ (max_le_iff.mp r).1
  obtain ⟨_,j,e⟩ := s _ (max_le_iff.mp r).2
  simpa only [R.left_pair,R.right_pair] using (ok n _ u _ v w).2 _ j e
end
end R5WRebase
