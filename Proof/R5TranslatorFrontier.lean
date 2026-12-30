import R5TranslatorUnified

/-! 统一译码器的高层边界。正层局部指数的剩余点不能由外层代换补齐。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Translator.Integration
open R5Series R5Series.Figure R5Series.Figure.Gate
open R5Global.Layers.ELimit.Global
open R5Global.Power (tag high low Window)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open BTBMS (Forest)
variable {K k : ℕ} {p : Data} {y : GeneratedExpr} {s : List ℕ} {x : Forest}

theorem above (h : Arch.Shape K false p) : R5Global.Power.high K ≤ p.1 := by
  cases h with
  | good a => exact (Piece.good a).band.low
  | power a b c =>
    obtain ⟨e,_,m,_⟩ := Zero.point a b.short.1 c
    have u := (Piece.good (a.good.pre a.wide)).band
    exact u.low.trans ((Gate.lt u.rank e).mpr m).le
  | high a g d l u =>
    have v := (Arch.high (Fall.marked a g d.short l) u).matched
    exact v.header.symm.trans_le (pre_le _ _)
  | point v _ _ n =>
    have h := (v.floor n).matched.1
    exact h.header.symm.trans_le (pre_le _ _)
  | @lower _ _ _ n _ _ _ _ _ v _ _ d l =>
    obtain ⟨e,_,m,_⟩ := Fall.point (v.floor n) (v.cap_four n) d.short.1 l
    have z := (v.floor n).matched.1
    exact (z.header.symm.trans_le (pre_le _ _)).trans ((Gate.lt z.rank e).mpr m).le

theorem no_arch (h : R5Global.Power.Window K y.val.val) : arches.toOrdinary y.val.val ≠ some x := by
  intro e
  obtain ⟨a,t⟩ := (Arch.graph _ _).mp e
  obtain rfl : a = K := t.outer.tier.1.symm.trans (R5Global.Power.tier h)
  exact h.2.2.not_ge (above t)

theorem program_prefix (a : Program.Key) : ∃ k, Program.weak a = R5Global.Power.low k ∨ Program.v k <+: Program.weak a := by
  cases a with
  | seed k => exact ⟨k,.inl rfl⟩
  | five k => exact ⟨k,.inr (List.prefix_append ..)⟩
  | row k m => exact ⟨k,.inr (List.prefix_append ..)⟩
  | first k m =>
    cases m with
    | zero => exact ⟨k,.inr (List.prefix_refl _)⟩
    | succ m =>
      obtain ⟨t,h⟩ := Program.bridge_pre k m
      exact ⟨k,.inr ⟨_,h.symm⟩⟩
  | inner k m n =>
    obtain ⟨t,h⟩ := Program.inner_pre k m n
    exact ⟨k,.inr ⟨_,h.symm⟩⟩

def Small (s : List ℕ) := R5Global.Closure.Core s ∧ ∀ k, s ≠ R5Global.Power.low k ∧ ¬ Program.v k <+: s

theorem small_window (b : R5Global.Power.Window K y.val.val) (l : Left y.val.val) : Small y.val.val := by
  have e : R5Global.Exponents.Left y.val.val := l.1.1.1.1.1
  have a : R5Global.Power.Can y.val.val := by
    unfold R5Global.Power.Can tag;rw [R5Global.Power.tier b];exact b
  refine ⟨((R5Global.Level.left y).mpr e.1).1,fun k => ⟨?_,?_⟩⟩
  · intro q
    have h : tag y.val.val = k := by rw [q,tag];change k+4-4=k;omega
    exact e.2.2 (by rw [h,q])
  rintro ⟨t,g⟩
  have h : tag y.val.val = k := by rw [←g,tag];change k+4-4=k;omega
  exact e.2.1 ⟨a,by rw [h,← g];exact le_of_not_gt (List.prefix_append (Program.v k) t).le⟩

theorem small_single (k : ℕ) (a : Option ℕ) (h : Small (Single.weak k a)) : False := by
  cases a with
  | none => exact h.1.2.2 [1,k+4] rfl
  | some n =>
    rw [← Single.y_eq] at h
    change Small (OmegaY.PTO.child (Single.W k) n).val.val at h
    cases n with
    | zero =>
      apply (h.2 k).1
      change (OmegaY.Expansion.Dynamics.next (Single.W k).val 0).val = _
      rw [OmegaY.Expansion.Dynamics.next_zero,Single.W_val];rfl
    | succ n =>
      obtain ⟨t,e⟩ := Single.W_pre k n
      exact h.1.1.2 (by rw [e];simp)

theorem small_header (h : Small s) (e : s.take 5 = R5PointWeak.A (k+4)) : False := by
  apply (h.2 k).2
  exact (List.prefix_append (Program.v k) [4]).trans (by rw [show Program.v k ++ [4] = s.take 5 from e.symm];exact List.take_prefix _ _)

theorem small_peaks (u : peaks.toOrdinary s = some x) (h : Small s) : False := by
  rw [peaks_iff,rows_iff,combined_iff,R5Translator.graph] at u
  rcases u with ((((⟨a,rfl,_⟩|⟨k,a,rfl,_⟩)|⟨k,a,rfl,_⟩)|⟨k,a,rfl,_⟩|⟨k,a,rfl,_⟩)|⟨k,a,rfl,_⟩)
  · obtain ⟨k,e|e⟩ := program_prefix a
    · exact (h.2 k).1 e
    exact (h.2 k).2 e
  · exact small_single k a h
  · rw [show Six.weak k a = Ladder.weak 6 k a by cases a <;> rfl] at h
    exact small_header h (R5Global.Layers.ladder (k:=k) (t:=6) (by omega) a)
  · exact small_header h (R5Global.Layers.ladder (k:=k) (t:=7) (by omega) a)
  · exact small_header h (R5Global.Layers.ladder (k:=k) (t:=8) (by omega) a)
  exact small_header h (R5Global.Layers.nine k a)

open R5TriProbe (R)
open OmegaY.PTO (rho)
variable {b : Cut}

theorem restricted (w : R5Global.Power.Window K y.val.val) (r : Left y.val.val) :
    Integration.source.toOrdinary y.val.val = some x ↔
      R5Global.Layers.Beyond.source.toOrdinary y.val.val = some x := by
  refine ⟨fun u => ?_,local_base (y.val.val,x)⟩
  have v := small_window w r
  rw [Integration.source,Translation.merge_iff,Translation.merge_iff,Translation.merge_iff] at u
  rcases u with (e|e|e)|e
  · exact (no_arch w e).elim
  · exact (small_peaks e v).elim
  · simp [R5Global.nil,v.1.1.1] at e
  exact e

theorem positive (w : R5Global.Power.Window (K+1) y.val.val) (e : rho y = R b) :
    MissingY y.val.val ↔ Remain y.val.val := by
  constructor
  · rintro ⟨r,h⟩
    refine ⟨r,?_⟩
    by_contra n
    obtain ⟨x,u⟩ := Option.ne_none_iff_exists'.mp n
    have a := (restricted (x:=x) w r).mpr ((Translation.merge_iff _ _ _ _).mpr (.inr u))
    rw [h] at a;contradiction
  intro m
  refine ⟨m.1,?_⟩
  by_contra n
  obtain ⟨x,u⟩ := Option.ne_none_iff_exists'.mp n
  have a := (restricted w m.1).mp u
  have z := (R5Global.Layers.ELimit.Global.pair _ (power _ (R5Global.Layers.ELimit.Global.base _
    (p:=(y.val.val,x)) a))).1
  change sums.toOrdinary y.val.val = some x at z
  rw [(double_none w e m).1] at z;contradiction

theorem dual (w : R5Global.Power.Window (K+1) y.val.val) (e : rho y = R b) :
    MissingB b.val.val ↔ RemainB b.val.val := by rw [← same e,← remain_iff e,positive w e]

theorem excluded (m : MissingY y.val.val) (e : rho y = R b) :
    unified.toOrdinary y.val.val = none ∧ unified.toWeak b.val.val = none := by
  have v : EqualRank y.val.val b.val.val := ⟨_,_,rfl,rfl,e⟩
  apply missing unified (p:=(y.val.val,b.val.val)) v
  intro h
  have z := necessary Integration.source (p:=(y.val.val,b.val.val)) ((unified_graph _ _).mp h) m.1
  change Integration.source.toOrdinary y.val.val = some b.val.val at z
  rw [m.2] at z;contradiction

open R5Global.Layers.Higher (M)
open R5Global.Layers.Beyond (N)
open R5Global.Exponents (index)

theorem frontier {a : Ordinal.{0}} (h : a = M K ∨ a = N K) :
    (∀ t : GeneratedExpr, R5Global.Power.Window (K+1) t.val.val → a ≤ index t →
      index t < R5Global.Layers.ELimit.roof a → ¬ MissingY t.val.val) ∧
    ∃ s x, R5Global.Power.Window (K+1) s.val.val ∧ rho s = R x ∧
      index s = R5Global.Layers.ELimit.roof a ∧ MissingY s.val.val ∧ MissingB x.val.val ∧
      unified.toOrdinary s.val.val = none ∧ unified.toWeak x.val.val = none := by
  obtain ⟨r,s,x,b,e,d,m,u,_⟩ := R5Global.Layers.ELimit.Global.first_missing h
  have v := (positive b e).mpr m
  refine ⟨?_,s,x,b,e,d,v,(dual b e).mpr u,excluded v e⟩
  intro t w l k c
  have q : rho t = R (R5WEquality.iso t) := (R5HighIntegrate.rank R5WEquality.iso t).symm
  exact r t w l k ((positive w q).mp c)

theorem not_total : ¬ R5Global.Total unified := by
  obtain ⟨s,_,_,_,_,v,_⟩ := (frontier (K:=0) (.inl rfl)).2
  exact fun h => total.mp h s v

end R5Translator.Integration
