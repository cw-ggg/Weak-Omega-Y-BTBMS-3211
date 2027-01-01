import R5ZSelfReverseStrip
/-! 只在第一次下降使用降价，随后各个真实孩子重新满足 Paid。 -/
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000
namespace R5ZSelfReverse
open OneY OneY.Numeric OneY.Normalization OneY.PairPTO Native Native.Blocks R5ZHZYMountain
open R5WReselectReview (Cut)
open R5ZSelfPeak
open R5TriProbe (R)
open R5PointAnchor (child gen)
local notation "C" => R5PointAnchor.code
variable {m n : ℕ} {z : RootAddress}

theorem restore {s : ZeroY.Expr} {H : ℕ → Prop} (g : Paid s H (R5ZSelfWindow.line m))
    (h : Bad s z) (pos : 0 < n) (l : tariff s z n ≤ high 1 1) :
    ∃ D : Cut, R D < R (slim m) ∧ ∃ W, Paid (expand s n) W D := by
  have a := payRoot h g
  obtain ⟨ok,pay⟩ := budget h g n
  have x : last s = m+1 := by have := g.size.trans (dim h);rw [lengthLine] at this;omega
  have shift {v : Word} {p : ℕ} (b : v ≤ tariff s z n) (t : Path (C (R5ZSelfWindow.line m)) v (last s) p) :
      Path (C (slim m)) v (last s) p := by rw [x] at t ⊢;exact carry (b.trans l) t
  obtain ⟨F,down,sh,sz,copy,join⟩ := Joint.local_cut (gen (slim m)) (shape m)
    (by rw [slim_length,x]) a.left ok (shift le_rfl pay) pos
  have same (i : ℕ) (hi : i ≤ n) (u : ℕ) (hu : u < last s) (v : Word) (p : ℕ)
      (t : Path (C (R5ZSelfWindow.line m)) v u p) := copy i hi u hu v p
        (R5ZHZYCut.route_iff.mpr ((R5ZSelfReverse.same m).path (by omega) (R5ZHZYCut.route_iff.mp t)))
  have seam (i : ℕ) (hi : i < n) (v : Word) (key : Allowed (last s) v) (b : v < tariff s z n) (p : ℕ)
      (t : Path (C (R5ZSelfWindow.line m)) v (last s) p) := join i hi v key b p (shift b.le t)
  obtain ⟨D,eq,lt⟩ := descent down
  obtain ⟨W,t,q,m⟩ := transfer h a.level g.guard g.cold n
  have w := dim h
  refine ⟨D,lt,W,t,q,eq.symm ▸ sh,by rw [eq,h.width];exact sz,?_,?_,?_,?_⟩
  · intro i u v p l e
    obtain ⟨j,b,r,s',tag,f,_⟩ := trace h l e
    exact g.levels (by rcases tag with y|y <;> omega) f
  · intro u v p l e
    obtain ⟨j,b,r,s',tag,f,_,mv,mp,limit⟩ := trace h l e
    have pd := g.low (by rcases tag with y|y <;> omega) f
    have image : Path F (R5ZHZYMountain.rename (last s) z.column b (need s 1 0 r j)) v p := by
      rw [mv,mp]
      rcases tag with ⟨vx,bn⟩|⟨rfl,bn,lo⟩
      · exact same b bn j vx _ s' pd
      exact seam b bn _ (allowed (by decide) f) (dynLow h lo) s' pd
    rw [eq]
    unfold need at image
    rw [key_shift] at image
    exact weaken image (key_le limit (by omega) (by omega))
  · intro u v p l e r yr
    obtain ⟨j,b,i,y,tag,f,_,mv,mp,_⟩ := trace h l e
    rw [mv] at l
    rw [mv,mp] at yr
    rw [eq,mv,mp,←shiftHigh (last s) z.column b r]
    rcases tag with ⟨jx,bn⟩|⟨rfl,bn,lo⟩
    · exact same b bn j jx _ y (g.mid (by omega) f r (sameMid h g
        (((graph s 1).row i).parent_left f) jx l (m _ bn _ jx) yr))
    obtain ⟨old,low⟩ := seamMid h g f lo bn l (m _ bn _ a.left) yr
    have k : z.layer ≠ 0 := by omega
    exact seam b bn _ (.inr ⟨1,r,by decide,rfl⟩) (by rw [tariff,if_neg k];exact high_strict 1 low)
      y (g.mid (by omega) f r old)
  intro u v p l e r
  obtain ⟨j,b,i,y,tag,f,_,mv,mp,_⟩ := trace h l e
  rw [eq,mv,mp,←shiftHigh (last s) z.column b r]
  rcases tag with ⟨jx,bn⟩|⟨_,_,lo⟩
  · exact same b bn j jx _ y (g.high (by omega) f r)
  have k := a.level
  have d := a.paid;rw [show z.layer=2 by omega] at d
  have := (a.top a.left (Nat.lt_succ_self _) (Nat.zero_lt_of_lt d)).1;omega

theorem discard {s : ZeroY.Expr} {H : ℕ → Prop} (g : Paid s H (R5ZSelfWindow.line m)) :
    ∃ D : Cut, R D < R (slim m) ∧ ∃ W, Paid (s.take (last s)) W D := by
  have w : length s = last s+1 := by rw [←g.size,lengthLine];unfold last;rw [←g.size,lengthLine];omega
  have x : last s = m+1 := by have := g.size.trans w;rw [lengthLine] at this;omega
  obtain ⟨D,lt,sh,sz,keep⟩ := trim (shape m) (show (C (slim m)).columns.length = last s + 1 by rw [slim_length,x])
  have save (v : Word) (i p : ℕ) (hi : i < last s) (t : Path (C (R5ZSelfWindow.line m)) v i p) :=
    keep v i p hi (R5ZHZYCut.route_iff.mpr ((same m).path (by omega) (R5ZHZYCut.route_iff.mp t)))
  have len := length_take s (last s) (by omega)
  have t := agree_take s (last s)
  have ⟨a,b⟩ := restrict g.guard g.cold (by omega : length (s.take (last s)) ≤ length s)
    (scores_valid (word (s.take (last s))) _ _) (fun _ _ _ _ _ j => takeScore _ _ _ _ _ (j.trans_eq len))
  refine ⟨_,lt,H,a,b,sh,sz.trans len.symm,?_,?_,?_,?_⟩
  · intro i u v p l e;rw [len] at l
    exact g.levels (by omega) ((t i u v l).symm.trans e)
  · intro u v p l e;rw [len] at l
    unfold need root;rw [t.root l]
    exact save _ _ _ l (g.low (by omega) ((t 0 u v l).symm.trans e))
  · intro u v p l e r k;rw [len] at l
    rw [Charge,takeScore _ _ _ _ _ l,takeScore _ _ _ _ _ l] at k
    exact save _ _ _ l (g.mid (by omega) ((t 1 u v l).symm.trans e) r k)
  intro u v p l e r;rw [len] at l
  exact save _ _ _ l (g.high (by omega) ((t 2 u v l).symm.trans e) r)

theorem step {t : ZeroY.Expr} (a : Step t (row m)) :
    ∃ D : Cut, R D < R (slim (m+3)) ∧ ∃ W, Paid t W D := by
  let s := row m
  obtain ⟨ne,n,rfl⟩ := step_iff_nonempty.mp a
  have f := discard (starts m)
  cases n with
  | zero =>
    rw [show expand s 0 = s.take (last s) from ZeroY.Expr.ext (expandValues_zero _ _)]
    exact f
  | succ n =>
    cases hz : findBadRoot s.values s.legal (last s) with
    | none =>
      rw [show expand s (n+1) = s.take (last s) from ZeroY.Expr.ext
        (expandValues_of_no_parent _ _ _ ((findBadRoot_none_iff _ _ _).mp hz))]
      exact f
    | some z => exact restore (starts m) hz (Nat.succ_pos _) (cheap hz _)

theorem squeezed (n : ℕ) : rank (row n) ≤ R (slim (n+3)) := by
  apply rank_le_of_children
  intro t h
  obtain ⟨_,l,_,g⟩ := step h
  exact (bound g).trans_lt l
end R5ZSelfReverse
