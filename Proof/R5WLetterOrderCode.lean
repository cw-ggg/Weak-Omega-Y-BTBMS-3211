import R5WRebase
import R5WTapesJoint
import R5WBodiesArray

/-! 完整块按母号换名，正位移在整个附高内连续计算。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5WLetterOrder
open R5WCode R5WInternal R5WBranches R5WPool R5WHistory R5WRebase R5WBlocks OneY.PairPTO.ACA
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
  (R : RawModel W) {m : Nat} (D : Decoder m) {a b c f : Raw.Func}

abbrev pack (x p f : N) := R.pair x (R.pair p f)
abbrev place (u : N) := R.left u
abbrev par (u : N) := R.left (R.right u)
abbrev tab (u : N) := R.right (R.right u)
abbrev atSite (u : N) := loc R (place R u)
abbrev index (u : N) := col R (place R u)

def Direct (u B : N) := base R (place R u) = R.S (par R u) ∧
  Parent R (get R (word R (place R u)) (index R u)) R.zero (par R u) ∧
  get R (tab R u) (par R u) = B ∧ ∀ k < par R u, ¬ B < get R (tab R u) k

def paint (u B k : N) := norm R (R.pair (R.pair (tab R u) (R.pair B (par R u)))
  (colAt R (raw R (atSite R u)) k))

def Whole (x y B : N) := ∃ k < len R (layer R (atSite R y)), present R (atSite R y) k ∧
  (∀ j < k, present R (atSite R y) j → present R (atSite R x) j ∧ paint R x B j = paint R y B j) ∧
  (¬present R (atSite R x) k ∨ EarlierCol R D (paint R x B k) (paint R y B k))

abbrev priced (x y B : N) := R5WRebase.Mixed R D (atSite R x) (tab R x) (atSite R y) (tab R y) (R.S B)

def Pair (x y B : N) :=
  (index R x = index R y → (Whole R D x y B ↔ priced R D x y B)) ∧
  (word R (place R x) = word R (place R y) → par R x = par R y → tab R x = tab R y →
   ¬ index R y < index R x → (∀ j < R.S (par R x), ∀ i < j, get R (tab R x) i < get R (tab R x) j) →
   ¬ priced R D x y B)

theorem direct_pr (x : Raw.PR a) (v : Raw.PR b) :
    Raw.PRPred (fun A t => Direct A (a A t) (b A t)) := by
  have l := loc_pr.comp x.left
  have p := x.right.left
  have f := x.right.right
  have t := (v.comp Raw.PR.id.left).lt (get_pr (f.comp Raw.PR.id.left) Raw.PR.id.right)
  refine ((l.left.right.eq p.succ).and ((parent_pr (get_pr l.left.left l.right) Raw.PR.zero p).and
    (((get_pr f p).eq v).and (t.neg.allBound p)))).of_iff ?_
  intro M _ _ Y A z
  simp only [Direct,tab,par,A.left_pair,A.right_pair]

theorem paint_pr (x : Raw.PR a) (v : Raw.PR b) (k : Raw.PR c) :
    Raw.PR (fun A t => paint A (a A t) (b A t) (c A t)) := by
  have l := loc_pr.comp x.left
  exact (show Raw.PR norm from compute_pr _ _).comp ((x.right.right.pair (v.pair x.right.left)).pair
    (col_pr (l.left.left.pair l.right) k))

theorem whole_pr (x : Raw.PR a) (y : Raw.PR b) (v : Raw.PR c) :
    Raw.PRPred (fun A t => Whole A D (a A t) (b A t) (c A t)) := by
  have p := Raw.PR.id.left
  have k := Raw.PR.id.right
  have l := (loc_pr.comp x.left).comp p
  have r := (loc_pr.comp y.left).comp p
  have u := paint_pr (x.comp p.left) (v.comp p.left) k
  have w := paint_pr (y.comp p.left) (v.comp p.left) k
  have pre := ((present_pr (r.comp p) k).imp ((present_pr (l.comp p) k).and (u.eq w))).allBound k
  have d := earlier_pr D (paint_pr (x.comp p) (v.comp p) k) (paint_pr (y.comp p) (v.comp p) k)
  refine (((present_pr r k).and (pre.and ((present_pr l k).neg.or d))).exBound (len_pr (loc_pr.comp y.left).left.left)).of_iff ?_
  intro M _ _ Y A z
  simp only [Whole,atSite,place,A.left_pair,A.right_pair]

theorem pair_pr (x : Raw.PR a) (y : Raw.PR b) (v : Raw.PR c) :
    Raw.PRPred (fun A t => Pair A D (a A t) (b A t) (c A t)) := by
  have p := Raw.PR.id.left
  have k := Raw.PR.id.right
  have l := loc_pr.comp x.left
  have r := loc_pr.comp y.left
  have f := x.right.right
  have g := y.right.right
  have w := mixed_pr D l f r g v.succ
  have q := f.comp p.left
  have t := (((get_pr q k).lt (get_pr q p.right)).allBound k).allBound x.right.left.succ
  have s := (l.left.left.eq r.left.left).imp ((x.right.left.eq y.right.left).imp
    ((f.eq g).imp ((r.right.lt l.right).neg.imp (t.imp w.neg))))
  refine (((l.right.eq r.right).imp ((whole_pr D x y v).iff w)).and s).of_iff ?_
  intro M _ _ Y A z
  simp only [Pair,tab,par,A.left_pair,A.right_pair]

def Check (u : N) := ∀ B < R.S u, ∀ x < R.S u, Realized R m u (place R x) → Direct R x B →
  ∀ y < R.S u, Realized R m u (place R y) → Direct R y B → Pair R D x y B

theorem check_pr : Raw.PRPred (fun A z => Check A D z) := by
  have p := Raw.PR.id.left
  have k := Raw.PR.id.right
  have h := ((real_pr m p.left.left k.left).imp ((direct_pr k p.left.right).imp
    (pair_pr D p.right k p.left.right))).allBound p.left.succ
  have q := ((real_pr m p.left k.left).imp ((direct_pr k p.right).imp h)).allBound p.succ
  refine (q.allBound Raw.PR.id.succ).of_iff ?_
  intro M _ _ Y A z
  simp only [Check,place,A.left_pair,A.right_pair]
end
end R5WLetterOrder
