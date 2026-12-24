import R5WRead

/-! Internal intervals of whole columns. The first disagreement in the
endpoints can precede the first disagreement of the two words. -/
set_option autoImplicit false
namespace R5WBodies
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WRead
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U I C B : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {A : Raw (Tests V)}

structure Row (I C : Type) where
  count : I
  width : I
  start : I → I
  stop : I → I
  col : I → C

variable [LinearOrder I]

section
variable (lt : C → C → Prop)

def DiffBy (x y : Row I C) := ∃ d, d < y.width ∧
  (∀ k, k < d → x.col k = y.col k) ∧ (d = x.width ∨ d < x.width ∧ lt (x.col d) (y.col d))

def Match (x y : Row I C) (i : I) := x.stop i = y.stop i ∧
  ∀ k, y.start i ≤ k → k < y.stop i → x.col k = y.col k

def BeforeBy (x y : Row I C) (i : I) := ∃ k, y.start i ≤ k ∧ k < y.stop i ∧
  (∀ j, y.start i ≤ j → j < k → x.col j = y.col j) ∧
  (k = x.stop i ∨ k < x.stop i ∧ lt (x.col k) (y.col k))

/-- A direct first parent starts every new block. All other first
parents are strictly internal to their own blocks. -/
structure Layout (zero : I) (succ : I → I) (level : C → I) (x : Row I C) : Prop where
  base : x.start zero = zero
  step : ∀ i, x.start (succ i) = x.stop i
  final : x.start x.count = x.width
  inside : ∀ i, i < x.count → x.start i < x.stop i ∧ x.stop i ≤ x.width
  root : ∀ i, i < x.count → level (x.col (x.start i)) = zero
  deep : ∀ i, i < x.count → ∀ k, x.start i < k → k < x.stop i → zero < level (x.col k)

theorem divideBy {zero : I} {succ : I → I} {level : C → I} {x y : Row I C}
    (lo : ∀ i, zero ≤ i) (pred : ∀ i, i = zero ∨ ∃ j, i = succ j)
    (next : ∀ i j, j < succ i ↔ j ≤ i) (mono : ∀ a b, lt a b → level a ≤ level b)
    (hx : Layout zero succ level x) (hy : Layout zero succ level y)
    (least : ∀ d, let p := fun i => x.count ≤ i ∨ x.stop i ≠ y.stop i ∨ d < y.stop i
                  (∃ i, i < y.count ∧ p i) → ∃ i, i < y.count ∧ p i ∧ ∀ j, j < i → ¬p j)
    (diff : DiffBy lt x y) :
    ∃ i, i < y.count ∧ (∀ j, j < i → j < y.count ∧ j < x.count ∧
      x.start j = y.start j ∧ Match x y j) ∧
      (i < x.count → x.start i = y.start i ∧ BeforeBy lt x y i) := by
  obtain ⟨d,dy,eq,lt⟩ := diff
  have self i := (next i i).mpr le_rfl
  obtain ⟨i,iy,bad,pre⟩ := least d (by
    rcases pred y.count with z|⟨i,h⟩
    · rw [← hy.final,z,hy.base] at dy; exact ((lo d).not_gt dy).elim
    refine ⟨i,h.symm ▸ self i,.inr (.inr ?_)⟩
    rwa [← hy.step,← h,hy.final])
  have prev (j) (l : j < i) : j < x.count ∧ x.stop j = y.stop j ∧ y.stop j ≤ d := by
    simpa only [not_or,not_le,not_not,not_lt] using pre j l
  have start (j) (l : j ≤ i) : x.start j = y.start j ∧ y.start j ≤ d := by
    rcases pred j with rfl|⟨k,rfl⟩
    · rw [hx.base,hy.base]; exact ⟨rfl,lo _⟩
    rw [hx.step,hy.step]; exact (prev k ((self k).trans_le l)).2
  refine ⟨i,iy,fun j l => ⟨l.trans iy,(prev j l).1,(start j l.le).1,(prev j l).2.1,
    fun k _ h => eq _ (h.trans_le (prev j l).2.2)⟩,?_⟩
  intro ix
  obtain ⟨e,le⟩ := start i le_rfl
  refine ⟨e,?_⟩
  rcases lt_or_ge d (y.stop i) with dl|dl
  · rcases lt_or_ge d (x.stop i) with dx|dx
    · exact ⟨d,le,dl,fun _ _ h => eq _ h,.inr ⟨dx,(lt.resolve_left
        (dx.trans_le (hx.inside i ix).2).ne).2⟩⟩
    exact ⟨x.stop i,e ▸ (hx.inside i ix).1.le,dx.trans_lt dl,
      fun _ _ h => eq _ (h.trans_le dx),.inl rfl⟩
  have ne : x.stop i ≠ y.stop i :=
    (bad.resolve_left ix.not_ge).resolve_right dl.not_gt
  rcases ne.lt_or_gt with small|big
  · exact ⟨x.stop i,e ▸ (hx.inside i ix).1.le,small,
      fun _ _ h => eq _ (h.trans (small.trans_le dl)),.inl rfl⟩
  have ltY : y.stop i < y.width := dl.trans_lt dy
  have si : succ i < y.count := by
    by_contra! rev
    have a : i < succ i := self i
    rcases rev.eq_or_lt with r|r
    · rw [← hy.final,r,hy.step] at ltY; exact lt_irrefl _ ltY
    exact iy.not_ge ((next ..).mp r)
  have root := hy.root _ si
  rw [hy.step] at root
  have deep := hx.deep i ix _ (by rw [e]; exact (hy.inside _ iy).1) big
  have small : level (x.col (y.stop i)) ≤ level (y.col (y.stop i)) := by
    rcases dl.eq_or_lt with rfl|l
    · exact mono _ _ (lt.resolve_left (big.trans_le (hx.inside _ ix).2).ne).2
    exact (congrArg level (eq _ l)).le
  exact (deep.not_ge (small.trans_eq root)).elim

end
/-- Only the two old endpoint graphs are used in minimisation. -/
theorem leastStop (H : HeadData V) {x y : Row (Num V) C}
    (u : NumGraph V x.stop) (v : NumGraph V y.stop) (d : Num V) :
    letI := numOrder H
    let p := fun i => x.count ≤ i ∨ x.stop i ≠ y.stop i ∨ d < y.stop i
    (∃ i, i < y.count ∧ p i) → ∃ i, i < y.count ∧ p i ∧ ∀ j, j < i → ¬p j := by
  letI := numOrder H
  intro p hp
  have get (f) (g : NumGraph V f) : Calc H {nat} f := by
    obtain ⟨w,e⟩ := g
    have a : Term {nat} (nat (V := V)) := .inl rfl
    exact (Def.entry (Term.const w.val) (a.fst nat) (Term.snd _ _)).congr fun z => (e z.1 z.2).trans eq_comm
  have a : Term {nat} (nat (V := V)) := .inl rfl
  have test : Def V {nat} p := by
    have eq : Def V {nat} (fun i => x.stop i = y.stop i) :=
      (get _ v).bind (numbers H) (get _ u)
    have le : Def V {nat} (fun i => x.count ≤ i) :=
      (Def.mem a (Term.const x.count.val)).neg.congr fun j => not_lt (a := j) (b := x.count)
    exact le.or (eq.neg.or (Eval.num_lt (H := H) (Eval.constant H d) (get _ v)))
  obtain ⟨i,⟨l,w⟩,h⟩ := leastNum H ((Def.mem a (Term.const y.count.val)).and test) hp
  exact ⟨i,l,w,fun j hj t => h j hj ⟨hj.trans l,t⟩⟩
variable [LinearOrder C]
abbrev Diff := DiffBy (I := I) (fun a b : C => a < b)
abbrev Before := BeforeBy (I := I) (fun a b : C => a < b)
end R5WBodies
