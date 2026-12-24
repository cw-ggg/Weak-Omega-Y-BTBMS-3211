import R5WTapesPrint
import R5WTerminal
import R5WRenderLink

/-! 从同一历史的实际栈读取首列与内部任意深度的引用。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5WTapes
open OmegaY.PTO.Gap Thin Reduct R5WDescent OneY.PairPTO.ACA Second Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WCode R5WInternal R5WPool R5WBranches R5WFreeze R5WTerminal
open R5WHistory (Book Extra Listed Attached)
open R5WKeys (trimmed sheet expr column rise)
open R5WRebase (paidRoot norm)
noncomputable section
variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {m : Nat} {A : Decoder m} {Q : Extra m} {d h : Num V → Num V} {s w f B x y : Num V}

theorem lines (names : BareRun.Named H) (book : Book R H A Q d h)
    (ad : Admissible H (OldInduction.old H ∘ d)) (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (ok : ∀ i, (coloursCheck m).check R (d i)) (c : R5WRebase.Covered R d w) (f B : Num V) :
    Lines R w f B := by
  obtain ⟨l,i,ne,t⟩ := c
  obtain ⟨n,q⟩ := R5WMixedRows.unbounded R names ad fall (max (R.pair w (R.pair f B)) (h i))
  obtain ⟨p,r⟩ := max_le_iff.mp q
  have a := ok n _ p
  simp only [R.left_pair,R.right_pair] at a
  apply a
  refine ⟨l,h i,(R5WBlocks.lt_next R).mpr r,?_⟩
  rw [show R5WMixedRows.terminal R m (h i) = d i from (book.finish i).2]
  exact ⟨ne,t⟩

theorem root_eq (w f B : Num V) : paidRoot R w f B =
    norm R (R.pair (R.pair f (R.pair B (phys R w))) (trimmed R w)) := by
  simp only [paidRoot,R5WRebase.paidCol,R5WBlocks.colAt,R5WPool.raw,R.left_pair,R.right_pair,
    add,PA.Arithmetic.add_zero,trimmed]
  by_cases e : R5WMixed.Bare R (loc R w)
  · rw [if_pos ⟨rfl,e⟩,if_pos e]
  rw [if_neg (fun h => e h.2),if_neg e]

theorem cited (c : R5WRender.Covered R s (phys R w) x) : Cited R s w (expr R x) := by
  intro i l tag j eq lt
  obtain ⟨p,_,v,t⟩ := c i l tag
  obtain rfl := R.succ_injective (v.symm.trans eq)
  exact t lt

theorem part (c : Cited R s w x) (l : R5WRender.Includes R x y) : Cited R s w y := by
  intro i h
  obtain ⟨j,b,e⟩ := l i h
  rw [← e];exact c j b

theorem read (src : Source R A d) (laws : R5WRender.Laws R A) (sound : R5WKeys.Sound R A)
    (scan : R5WRender.Inspected R d) {i : Num V} (ls : Listed R (d i) (base R w) s)
    (att : Attached R s (base R w) (word R w) s) (bound : col R w < len R (word R w))
    (print : Lines R w f B) : Tape R s w f B := by
  have high : phys R w < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ bound
  have law := (((src.inspect i).layer ls).2 _ high (base_le R _ _)).1
  rw [show get R s (phys R w) = head R w from att.2.2 _ bound] at law
  have keep : R.zero < start R w ∨ R.right (get R (head R w) R.zero) ≠ R.zero := by
    unfold start;split
    · exact .inl ((R5WBlocks.lt_next R).mpr le_rfl)
    exact .inr (by assumption)
  let a := R5WRender.entire R s (phys R w) (start R w)
  have layout := scan i s w ls att bound (start R w)
  have all : Cited R s w (expr R a) := cited R ((layout R.zero).2 keep)
  have cols {j} (l : j < len R a) : Cited R s w (column R (get R a j)) :=
    part R all ((laws a a a).1.1 j l)
  have edit : Rewrite R (phys R w) f B (trimmed R w) := by
    unfold trimmed;split
    · exact print.2.1
    exact print.1
  have size : len R (trimmed R w) = len R (paidRoot R w f B) := by rw [root_eq];exact edit.1
  constructor
  · intro k;rw [← size];exact (R5WKeys.trimmed_eq sound w k).1
  · intro k l
    rw [← size] at l
    have t := (R5WKeys.trimmed_eq sound w k)
    have h := t.1.mp l
    obtain ⟨j,lower,par,_⟩ := law.2.2 _ h
    have paint := edit.2 k l
    rw [t.2 l] at paint
    dsimp only
    rw [root_eq]
    refine ⟨⟨j,par,paint.1 _ lower par.2⟩,paint.2,?_⟩
    have q : R5WRender.Layout R w (start R w) k a := (layout k).1
    have r := q.2.1.mpr h
    have v := part R (cols q.1) ((laws (get R a R.zero) a a).1.2.1 _ r).2
    rw [q.2.2.1 r] at v
    exact v
  intro k h
  have q := (layout k).1.2.2.2 h.1
  have l := q.1.mpr h.2
  exact ⟨print.2.2 k ((R5WBlocks.shift_ge R _ _).trans_lt h.2.1) h,by rw [← q.2 l];exact cols l⟩

theorem tapes (names : BareRun.Named H) (book : Book R H A Q d h)
    (ad : Admissible H (OldInduction.old H ∘ d)) (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (src : Source R A d) (laws : R5WRender.Laws R A) (sound : R5WKeys.Sound R A)
    (scan : R5WRender.Inspected R d) (ok : ∀ i, (coloursCheck m).check R (d i)) : Tapes R d := by
  intro i s w ls att bound _ _ f b
  exact read R src laws sound scan ls att bound (lines R names book ad fall ok
    ⟨bound,i,R5WRebase.nonzero src fall i,s,ls,att⟩ f (R.S b))
end
end R5WTapes
