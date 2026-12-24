import R5WSmallLettersInk
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WSmallLetters
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open R5WInternal R5WFreeze R5WChanges Classical
open HeadClock R5WRegister R5WDescent R5WPrices R5WChoose R5WArrivals R5WKeys
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A B C : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : ℕ} {D : R5WCode.Decoder n} [LinearOrder A] [LinearOrder B] [LinearOrder C]
  {x y : Old V} {u v w i : Num V} {j : Nat} (s : R5WPrices.Sound R D) (names : BareRun.Named H)
  (d : TextOrder R H A)

abbrev capAt (j : Nat) := capText d (pureZero s names) j

structure Opened (j : Nat) (x : Old V) (w : Num V) : Prop where
  lo : capAt s names d j < d.weight x w
  hi : d.weight x w < capAt s names d (j+1)
  pre : ∀ i < point R H j, text R H x w i =
    text R H x (tapeCap R (baseAt R H x) (j+1)) i
  live : point R H j < len R w
  tag : let a := R.left (get R w (point R H j)); a = R.zero ∨ a = R.S R.one
  ext : R.right (get R w (point R H j)) ≤ baseAt R H x

include s names in
theorem limits (r : Num V) (j : Nat) :
    len R (tapeCap R r j) < point R H j ∧ point R H j < len R (tapeCap R r (j+1)) := by
  rw [← pivot_eq s names r]
  have l : len R (tapeCap R r (j+1)) = R.S (R.S (R.S (pivot R r j))) := (s.check _ r).1.1
  have inc (u) : u < R.S u := (R5WBlocks.lt_next R).mpr le_rfl
  have grow (u) := (inc u).trans ((inc _).trans (inc _))
  rw [l]
  exact ⟨grow _,grow _⟩

theorem view (o : R5WPrices.Ordered R H x) (log : Logged R H x u)
    (shape : Shape R j (baseAt R H x) (expr R u)) :
    expr R u = tapeCap R (baseAt R H x) j ∨ Opened s names d j x (expr R u) := by
  rcases shape with eq|⟨l,ag,tag,ext,_⟩
  · exact .inl eq
  right
  let r := baseAt R H x
  have q := pivot_eq s names r j
  change pivot R r j = _ at q
  unfold r at q
  rw [q] at l ag tag ext
  obtain ⟨below,above⟩ := limits s names r j
  have pre (i) (h : i < point R H j) : text R H x (expr R u) i =
      text R H x (tapeCap R r (j+1)) i := by
    rw [text,text,if_pos (h.trans l),if_pos (h.trans above),ag _ h]
  refine ⟨?_,?_,pre,l,tag,ext⟩
  · rw [capAt,← cap_equal s names d x]
    apply (d.cmp ..).mpr
    refine ⟨len R (tapeCap R r j),?_,?_⟩
    · intro i h
      exact ((pureCaps s names x).pre j i (by rw [← cap_size s names r];exact h)).trans
        (pre i (h.trans below)).symm
    rw [text,text,if_neg (lt_irrefl _),if_pos (below.trans l)]
    exact WithBot.bot_lt_coe _
  rw [capAt,← cap_equal s names d x]
  apply (d.cmp ..).mpr
  refine ⟨_,pre,?_⟩
  rw [text,text,if_pos l,if_pos above]
  apply WithBot.coe_lt_coe.mpr
  refine glyph_lt s o (log _ l) (cap_logged s x (j+1) _ above) ?_
  have head : get R (tapeCap R r (j+1)) (point R H j) = R.pair (R.S R.one) (R.S r) := by
    rw [← pivot_eq s names r]
    exact (s.check (cap R r j) r).1.2.2.2.2.2.1
  unfold r at head
  rw [head,smaller,R.left_pair,R.right_pair]
  rcases tag with t|t
  · exact .inl (t.trans_lt ((R5WBlocks.zero_le R _).trans_lt ((R5WBlocks.lt_next R).mpr le_rfl)))
  exact .inr ⟨t,(R5WBlocks.lt_next R).mpr ext⟩

theorem opened_mono (a : Opened s names d j x (expr R u)) (b : Opened s names d j y v)
    (log : Logged R H x u) (le : d.weight x (expr R u) ≤ d.weight y v) :
    markAt R H j x (expr R u) ≤ markAt R H j y v := by
  by_contra! lt
  apply le.not_gt
  apply (d.cmp ..).mpr
  refine ⟨point R H j,fun k l => ?_,?_⟩
  · have ha := cap_equal s names d x (OldInduction.old H R.zero) (j+1)
    have hb := cap_equal s names d y (OldInduction.old H R.zero) (j+1)
    exact (b.pre k l).trans ((congrFun ((d.same ..).mp (hb.trans ha.symm)) k).trans (a.pre k l).symm)
  rw [text,text,if_pos b.live,if_pos a.live]
  apply WithBot.coe_lt_coe.mpr
  have ta := (nonzero_ink (log _ a.live) ((zero_le H _).trans_lt lt)).1
  rcases b.tag with tb|tb
  · exact Prod.Lex.lt_iff.mpr (.inl (Prod.Lex.lt_iff.mpr (.inl (show
      R.left (get R v (point R H j)) < R.left (get R (expr R u) (point R H j)) by
        rw [tb,ta]; exact (R5WBlocks.zero_le R _).trans_lt ((R5WBlocks.lt_next R).mpr le_rfl)))))
  have x0 := (s.base _ _).2.2.2.2.mp a.ext
  have y0 := (s.base _ _).2.2.2.2.mp b.ext
  unfold baseAt at x0 y0
  exact Prod.Lex.lt_iff.mpr (.inr ⟨by simp only [glyph,ofLex_toLex,x0,y0,ta,tb],lt⟩)

include s names d in
theorem identify (o : R5WPrices.Ordered R H x) (log : Logged R H x u)
    (w : Witness R n (baseAt R H x) (expr R u))
    (l : d.weight x (expr R u) ∈ Set.Ico (capAt s names d j) (capAt s names d (j+1))) :
    Shape R j (baseAt R H x) (expr R u) := by
  obtain ⟨k,_,h⟩ := w
  have inc : StrictMono (capAt s names d) := increasing ..
  have r : d.weight x (expr R u) ∈ Set.Ico (capAt s names d k) (capAt s names d (k+1)) := by
    rcases view s names d o log h with q|q
    · rw [q,cap_equal s names d x (OldInduction.old H R.zero)]
      exact ⟨le_rfl,inc (Nat.lt_succ_self _)⟩
    exact ⟨q.lo.le,q.hi⟩
  have eq : k = j := by
    have := inc.lt_iff_lt.mp (r.1.trans_lt l.2)
    have := inc.lt_iff_lt.mp (l.1.trans_lt r.2)
    omega
  exact eq ▸ h

include s names in
theorem lower_bound (o : R5WPrices.Ordered R H x) (log : Logged R H x u)
    (p : Shape R j (baseAt R H x) (expr R u))
    (o' : R5WPrices.Ordered R H y) (log' : Logged R H y v)
    (q : Shape R j (baseAt R H y) (expr R v))
    (le : d.weight x (expr R u) ≤ d.weight y (expr R v)) :
    Below R H x (expr R u) (markAt R H j y (expr R v)) := by
  rcases view s names d o log p with eq|a
  · rw [eq]
    exact pure_bound s x j _
  rcases view s names d o' log' q with eq|b
  · rw [eq,cap_equal s names d y (OldInduction.old H R.zero)] at le
    exact (a.lo.not_ge le).elim
  exact fun i l => (dominated s names p o log _ l).trans (opened_mono s names d a b log le)
end
end R5WSmallLetters
