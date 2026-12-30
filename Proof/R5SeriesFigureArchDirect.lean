import R5SeriesFigureArchFamily

/-! 直接族。所有正父号上界下均有严格新增的共尾幂式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}
open R5WReselectReview (Cut)

theorem example_near (K i m : ℕ) : Near (3+i+m) (2+i) (Wave.base K i m) ↔ i = 0 ∧ m = 0 := by
  have a0 := Wave.roof K i m
  have g : 0 < 2+i := by omega
  have h := Cycle.example_tight K i m
  rw [Wave.start,Cycle.tight_iff a0 g (short_unit _) (a0.lower g)] at h
  simpa only [Near,true_and] using h

def second_base (K i m : ℕ) := pack (3+i+m) (2+i) (Wave.base K i m) (bump (unit K))

def direct (K i m n k : ℕ) := Fall.sample K (row (Cycle.crest (second_base K i m)) n) k

theorem series (a0 : Roof K j r p) (g : 0 < r) (n : ℕ) :
    let s := pack j r p (bump (unit K))
    let f := Fall.sample K (row (Cycle.crest s) n)
    (∀ i, Added (f i)) ∧ StrictMono (fun i => (f i).2) ∧
    ∀ w : Cut, w.val.val < (row (Cycle.crest s) (n+1)).2 → ∃ i, w.val.val < (f i).2 := by
  have k : Shape K true (bump (unit K)) := .base (Zero.Form.one _).bump
  have l := under_bump a0 g (short_unit K).1 (a0.lower g)
  have h : ¬Cycle.Tight j r (pack j r p (bump (unit K))) := by
    intro h
    have e := congrArg (fun q : Data => q.1.length) (Cycle.tiny a0 k.short h)
    change 4 = 3 at e;omega
  have v := crest_seat a0 g k.short l h
  refine ⟨?_,(v.series k (crest_mem _) n).2⟩
  intro i;obtain ⟨c0,l0,_⟩ := v.build k (crest_mem _) n i
  exact added_whole a0 g k l h n c0 l0

theorem examples (K i m n : ℕ) :
    let p := Wave.base K i m
    let q := bump (unit K)
    let s := second_base K i m
    let t := limit (3+i+m) (2+i) p q
    Success t ∧ (Added t ↔ ¬ (i = 0 ∧ m = 0)) ∧
      next t n = (if i = 0 ∧ m = 0 then iterate s q n else ladder s n) ∧
      Success (next t n) ∧ (∀ k, Added (direct K i m n k)) ∧ StrictMono (fun k => (direct K i m n k).2) ∧
      ∀ w : Cut, w.val.val < (row (Cycle.crest s) (n+1)).2 → ∃ k, w.val.val < (direct K i m n k).2 := by
  have a0 := Wave.roof K i m
  have g : 0 < 2+i := by omega
  have d0 : Shape K true (bump (unit K)) := .base (Zero.Form.one _).bump
  have l := under_bump a0 g (short_unit _).1 (a0.lower g)
  have e := children_eq a0 g d0.short l n
  refine ⟨(Shape.limit_at a0 g d0 l).pair,?_,?_,?_,series a0 g n⟩
  · rw [← example_near K i m,limit];split
    · rename_i h
      have f := (Cycle.Shape.port (δ:=false) a0 g (.base (Zero.Form.one _).bump.bump)
        (under_bump a0 g d0.short.1 l)).pair
      exact iff_of_false (fun u => Option.some_ne_none _ (f.1.symm.trans u.2.1)) (not_not.mpr h)
    exact iff_of_true (added_peak a0 g d0 l ‹_›) ‹_›
  · simpa only [children,example_near,second_base] using e
  rw [e];exact (Shape.child a0 g d0 l n).pair

end R5Series.Figure.Gate.Arch
