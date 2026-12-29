import R5HighPriceCompare
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5HighPrice
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open R5WChanges R5WPrices R5WRegister R5WBlocks Classical
noncomputable section
variable {U A C J : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d K n : ℕ} {D : R5WCode.Decoder d} [LinearOrder A] [LinearOrder C] [LinearOrder J]
  {P : R5WKeys.Parts H A J} {F : Alphabet A C}

namespace Table
variable (T : Table R D P F K n) (z : Ranks H C K) {x y : Old V} {i j : Num V}

def blank (_T : Table R D P F K n) (x : Old V) (i : Num V) :=
  ∀ t < R.S i, P.height x t = F.cap 0

def cost (x : Old V) (i : Num V) : R5HighPay.Quote H (n+1) K :=
  if T.blank x i then toLex (.inl i) else toLex (.inr (T.price z x i))

def ready (x : Old V) := ∀ i, i < T.len x → ¬ T.blank x i → T.covered z x i

variable {T z}

theorem physical (a : T.cost z x i = toLex (.inl j)) :
    j = i ∧ ∀ t, t < i → T.cost z x t = toLex (.inl t) := by
  unfold cost at a
  split at a
  · next b =>
    refine ⟨(Sum.inl.inj (toLex.injective a)).symm,fun t l => ?_⟩
    exact if_pos fun s u => b _ (u.trans_le (((R5WBlocks.next R).mpr l).trans ((lt_next R).mpr le_rfl).le))
  exact (Sum.inr_ne_inl (toLex.injective a)).elim

theorem Row.pure (h : T.Row x) (l : i < T.len x) (p : T.blank x i) :
    T.full x i = bare (F.cap 0) (R.S i) := bare_word (h.prefix l) p

theorem Row.positive (h : T.Row x) (l : i < T.len x) (p : ¬ T.blank x i) :
    F.lo 0 < T.full x i R.zero := by
  unfold blank at p
  push Not at p
  obtain ⟨b,u,v⟩ := p
  have gt := lt_of_le_of_ne (h.bounds b (u.trans_le ((R5WBlocks.next R).mpr l))).1 v.symm
  have a := h.prefix l
  have w : ∃ t < R.S i, keep R D (col R H x) (R.S i) t ∧ F.cap 0 < P.height x t := by
    by_cases e : keep R D (col R H x) (R.S i) b
    · exact ⟨b,u,e,gt⟩
    have m := mt (a.iff_keep u).mpr e
    push Not at m
    obtain ⟨t,k,_,f⟩ := m
    obtain ⟨s,_,g,t',q⟩ := a.dom u k f
    exact ⟨s,g,t',gt.trans q⟩
  obtain ⟨t,k,g,e⟩ := w
  refine lt_of_lt_of_le ?_ (a.anti (zero_le R (count R D (col R H x) (R.S i) t)))
  rw [at_keep R D _ k g]; exact WithBot.coe_lt_coe.mpr e

theorem Row.mixed (h : T.Row x) (g : T.Row y) (l : i < T.len x) (r : j < T.len y)
    (p : T.blank x i) (q : ¬ T.blank y j) : T.full x i R.zero < T.full y j R.zero := by
  rw [h.pure l p,bare,if_pos ((lt_next R).mpr (zero_le R i))]
  exact g.positive r q

theorem Row.cost_lt (h : T.Row x) (g : T.Row y) (l : i < T.len x) (r : j < T.len y)
    (cov : ¬ T.blank x i → ¬ T.blank y j → T.covered z x i ∧ T.covered z y j) :
    T.cost z x i < T.cost z y j ↔ Diff (T.full x i) (T.full y j) := by
  unfold cost
  split <;> rename_i p <;> split <;> rename_i q
  · rw [Sum.Lex.inl_lt_inl_iff,h.pure l p,g.pure r q]
    refine ⟨fun e => bare_lt _ ((lt_next R).mpr ((R5WBlocks.next R).mpr e)),?_⟩
    rintro ⟨t,_,w⟩
    have a : t < R.S j := by
      by_contra d
      simp only [bare,if_neg d] at w
      exact w.not_ge bot_le
    have b : R.S i ≤ t := by
      by_contra! d
      simp only [bare,if_pos d,if_pos a,lt_self_iff_false] at w
    exact (R5WBlocks.next R).mp (b.trans ((lt_next R).mp a))
  · exact iff_of_true (Sum.Lex.sep _ _) ⟨R.zero,fun _ t => ((zero_le R _).not_gt t).elim,
      h.mixed g l r p q⟩
  · refine iff_of_false (fun t => (Sum.Lex.inl_lt_inr _ _).asymm t) fun t => ?_
    exact (g.mixed h r l q p).not_ge (head_le R (x := i) (y := j) (.inl t))
  rw [Sum.Lex.inr_lt_inr_iff]
  exact h.price_lt g l r (cov p q).1 (cov p q).2

theorem Row.cost_eq (h : T.Row x) (g : T.Row y) (l : i < T.len x) (r : j < T.len y)
    (cov : ¬ T.blank x i → ¬ T.blank y j → T.covered z x i ∧ T.covered z y j) :
    T.cost z x i = T.cost z y j ↔ T.full x i = T.full y j := by
  have a := h.cost_lt g l r cov
  have b := g.cost_lt h r l (fun u v => (cov v u).symm)
  constructor
  · intro e
    rcases tri R D T.names P x y (R.S i) (R.S j) with w|u|w
    · exact ((a.mpr w).ne e).elim
    · exact u
    exact ((b.mpr w).ne e.symm).elim
  intro e
  refine le_antisymm (le_of_not_gt fun u => ?_) (le_of_not_gt fun u => ?_)
  · obtain ⟨t,_,f⟩ := b.mp u
    exact f.ne (congrFun e.symm t)
  obtain ⟨t,_,f⟩ := a.mp u
  exact f.ne (congrFun e t)

theorem Row.increasing (h : T.Row x) (u : T.ready z x) :
    StrictMonoOn (T.cost z x) (Set.Iio (T.len x)) := by
  intro i l j r a
  exact (h.cost_lt h l r (fun p q => ⟨u i l p,u j r q⟩)).mpr
    ((h.prefix r).rise ((lt_next R).mpr ((R5WBlocks.next R).mpr a)))

end Table
end
end R5HighPrice
