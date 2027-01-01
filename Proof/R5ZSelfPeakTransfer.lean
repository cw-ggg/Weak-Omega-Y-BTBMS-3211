import R5ZSelfPeakMiddle
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZSelfPeak
open OneY OneY.Numeric OneY.Normalization OneY.PairPTO Native Native.Blocks R5ZHZYMountain
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5PointAnchor (gen)
local notation "C" => R5PointAnchor.code
variable {s : ZeroY.Expr} {z : RootAddress} {i u r v p n b j : ℕ} {H W : ℕ → Prop} {B D : Cut}
def tariff (s : ZeroY.Expr) (z : RootAddress) (n : ℕ) :=
  if z.layer = 0 then need s 1 0 z.row (last s) else high 1 (fee s z n)

theorem budget (h : Bad s z) (g : Paid s H B) (n : ℕ) : Allowed (last s) (tariff s z n) ∧
    Path (C B) (tariff s z n) (last s) z.column := by
  have a := payRoot h g
  have l : last s < length s := by rw [dim h];omega
  have y := control h
  rw [tariff]
  split
  · next k => rw [k] at y;exact ⟨allowed (by decide) y,g.low l y⟩
  next k =>
    refine ⟨.inr ⟨1,_,by decide,rfl⟩,?_⟩
    rcases (show z.layer = 1 ∨ z.layer = 2 by have := a.level;omega) with e|e
    · rw [e] at y
      exact g.mid l y _ (.inl (by rw [fee,if_neg (by omega)];exact payEdge y))
    rw [e] at y;exact g.high l y _

theorem dynLow (h : Bad s z)
    (r : 0 < z.layer ∨ 0 = z.layer ∧ u < z.row) :
    need s 1 0 u (last s) < tariff s z n := by
  rw [tariff];split
  · next e =>
    have t := cheaper h (by omega : z.layer ≤ 1) r
    rwa [e] at t
  exact low (by decide : 0 < 1) _ _

theorem shiftHigh (x c b r : ℕ) : R5ZHZYMountain.rename x c b (high 1 r) = high 1 r :=
  key_shift 1 1 0 r c x b

theorem descend (h : Bad s z) (g : Paid s H B) (pos : 0 < n) :
    ∃ D : Cut, R D < R B ∧ ∃ W, Paid (expand s n) W D := by
  have a := payRoot h g
  obtain ⟨ok,pay⟩ := budget h g n
  obtain ⟨F,down,sh,sz,same,seam⟩ := Joint.local_cut (gen B) g.shape (g.size.trans (dim h))
    a.left ok pay pos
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

theorem takeScore (s : ZeroY.Expr) (n i p v : ℕ) (l : v < n) :
    T (s.take n) i p v = T s i p v := by
  by_cases e : p = v
  · subst p;exact diag_take s i l
  apply score_ext;intro q
  change q < score (graph (s.take n) i) p v ↔ q < score (graph s i) p v
  rw [score_iff _ e,score_iff _ e]
  exact ParentForest.ancestor_prefix_iff _ _ n (agree_take _ _ i q) l

theorem pop (g : Paid s H B) (pos : 0 < length s) :
    ∃ D : Cut, R D < R B ∧ ∃ W, Paid (s.take (last s)) W D := by
  have w : length s = last s+1 := by unfold last;omega
  obtain ⟨D,lt,sh,sz,save⟩ := trim g.shape (g.size.trans w)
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

theorem step (g : Paid s H B) {t : ZeroY.Expr} (a : Step t s) :
    ∃ D : Cut, R D < R B ∧ ∃ W, Paid t W D := by
  obtain ⟨ne,n,rfl⟩ := step_iff_nonempty.mp a
  have f := pop g (List.length_pos_iff.mpr ne)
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
    | some z => exact descend hz g (Nat.succ_pos _)

theorem bound (g : Paid s H B) : rank s ≤ R B := by
  induction s using wf.induction generalizing B H with
  | h s ih =>
    apply rank_le_of_children
    intro t a
    obtain ⟨D,lt,W,f⟩ := step g a
    exact (ih t a f).trans_lt lt
end R5ZSelfPeak
