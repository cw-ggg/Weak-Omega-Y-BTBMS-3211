import R5WLinkPricesBase

/-! 原程序在两行归约前缀的同一序号处比较抬高后的实字。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WLinkPrices
open R5WInternal R5WCode R5WHistory R5WChanges R5WPrices OneY.PairPTO.ACA
noncomputable section
variable {N A : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {n : Nat} (D : Decoder n) {f g h : Raw.Func}

def pack (c k i t : N) := R.pair (R.pair c k) (R.pair i t)
abbrev colAt (x : N) := R.left (R.left x)
abbrev stop (x : N) := R.right (R.left x)
abbrev raisedAt (i t c : N) := R.left (move R (R.S i) (diff R (R.pair t i)) c)
abbrev datum (x p : N) := raisedAt R (R.left (R.right x)) (R.right (R.right x)) (val R (colAt R x) p)
abbrev total (x : N) := R5WPrices.count R D (colAt R x) (stop R x) (stop R x)
abbrev coded (x : N) (u : N → A) := R5WPrices.word R D (colAt R x) u (stop R x)

def Hit (x p r : N) := keep R D (colAt R x) (stop R x) p ∧
  R5WPrices.count R D (colAt R x) (stop R x) p = r

def Below (x y r : N) := ∃ q < stop R y, Hit R D y q r ∧
  ∀ p < stop R x, Hit R D x p r → W (indexOf D.compare.program) (datum R x p) (datum R y q)

def Earlier (x y : N) := ∃ r < total R D y, Below R D x y r ∧
  ∀ j < r, ¬ Below R D x y j ∧ ¬ Below R D y x j

theorem datum_pr (x : Raw.PR f) (p : Raw.PR g) :
    Raw.PR (fun B z => datum B (f B z) (g B z)) :=
  (move_pr x.right.left.succ (diff_pr.comp (x.right.right.pair x.right.left)) (get_pr x.left.left p).right).left

theorem hit_pr (x : Raw.PR f) (p : Raw.PR g) (r : Raw.PR h) :
    Raw.PRPred (fun B z => Hit B D (f B z) (g B z) (h B z)) := by
  have t := x.left.pair p
  refine (((maxima D).test.pre t).and (((maxima D).count_pr.comp t).eq r)).of_iff ?_
  intro M _ _ V B z
  simp only [Hit,R5WPrices.count,R5WBlocks.Scan.count,maxima,colAt,stop,B.left_pair,B.right_pair,B.pair_unpair]

theorem below_pr (x : Raw.PR f) (y : Raw.PR g) (r : Raw.PR h) :
    Raw.PRPred (fun B z => Below B D (f B z) (g B z) (h B z)) := by
  have u := Raw.PR.id.left
  have q := Raw.PR.id.right
  have t := call_pr _ D.compare.bounded (datum_pr (x.comp u.left) q) (datum_pr (y.comp u.left) u.right)
  have p := ((hit_pr D (x.comp u.left) q (r.comp u.left)).imp t).allBound (x.comp u).left.right
  refine (((hit_pr D (y.comp u) q (r.comp u)).and p).exBound y.left.right).of_iff ?_
  intro M _ _ V B z
  simp only [Below,stop,B.left_pair,B.right_pair]

theorem earlier_pr : R5WInternal.Reads (fun B => Earlier B D) := by
  intro f g x y
  have u := Raw.PR.id.left
  have q := Raw.PR.id.right
  have a := below_pr D (x.comp u.left) (y.comp u.left) q
  have b := below_pr D (y.comp u.left) (x.comp u.left) q
  have s := (maxima D).count_pr.comp (y.left.pair y.left.right)
  refine (((below_pr D (x.comp u) (y.comp u) q).and ((a.neg.and b.neg).allBound q)).exBound s).of_iff ?_
  intro M _ _ V B z
  simp only [Earlier,total,R5WPrices.count,R5WBlocks.Scan.count,colAt,stop,B.left_pair,B.right_pair,B.pair_unpair]

variable [LinearOrder A] {x y : N} {u v : N → A}

def Letters (x y : N) (u v : N → A) := ∀ p < stop R x, ∀ q < stop R y,
  W (indexOf D.compare.program) (datum R x p) (datum R y q) ↔ u p < v q

variable {R D}

theorem below_iff (h : Letters R D x y u v) (r : N) :
    Below R D x y r ↔ coded R D x u r < coded R D y v r := by
  constructor
  · rintro ⟨q,l,⟨g,rfl⟩,b⟩
    unfold coded
    rw [at_keep R D v l g]
    by_cases s : R5WPrices.count R D (colAt R y) (stop R y) q < total R D x
    · obtain ⟨p,t,a,e⟩ := pos R D s
      rw [← e,at_keep R D u t a]
      exact WithBot.coe_lt_coe.mpr ((h _ t _ l).mp (b _ t ⟨a,e⟩))
    rw [R5WPrices.word,dif_neg s];exact WithBot.bot_lt_coe _
  intro lt
  have m : r < total R D y := by
    by_contra t
    rw [show coded R D y v r = ⊥ by rw [coded,R5WPrices.word,dif_neg t]] at lt
    exact lt.not_ge bot_le
  obtain ⟨q,l,a,rfl⟩ := pos R D m
  refine ⟨q,l,⟨a,rfl⟩,fun p t w => (h _ t _ l).mpr ?_⟩
  unfold coded at lt
  rw [at_keep R D v l a,← w.2,at_keep R D u t w.1] at lt
  exact WithBot.coe_lt_coe.mp lt

theorem earlier_iff (h : Letters R D x y u v) (g : Letters R D y x v u) :
    Earlier R D x y ↔ Diff (coded R D x u) (coded R D y v) := by
  simp only [Earlier,below_iff h,below_iff g]
  constructor
  · rintro ⟨r,_,l,t⟩
    exact ⟨r,fun j b => le_antisymm (not_lt.mp (t _ b).2) (not_lt.mp (t _ b).1),l⟩
  rintro ⟨r,e,l⟩
  refine ⟨r,?_,l,fun j b => ⟨(e j b).not_lt,(e j b).symm.not_lt⟩⟩
  by_contra t
  rw [show coded R D y v r = ⊥ by rw [coded,R5WPrices.word,dif_neg t]] at l
  exact l.not_ge bot_le
end
end R5WLinkPrices
