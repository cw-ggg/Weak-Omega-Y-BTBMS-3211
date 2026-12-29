import R5WPrices
import R5HighPayRows

/-! 将同一物理前缀整段归约，单独计数最大字，再按双裸叶数降序读段。 -/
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

structure Table (R : RawModel (Tests V)) (D : R5WCode.Decoder d) (P : R5WKeys.Parts H A J)
    (F : Alphabet A C) (K n : ℕ) where
  names : BareRun.Named H
  test : Caps P F
  len : Old V → Num V

namespace Table
variable (T : Table R D P F K n) {x y : Old V} {i j : Num V}

structure Row (x : Old V) : Prop where
  read : R5WPrices.Reads R D (col R H x) (P.height x) (T.len x)
  bounds : ∀ t < T.len x, P.height x t ∈ Set.Icc (F.cap 0) (F.cap (K+1))
  tops : ∀ f : Fin (n+2) → Num V, StrictMono f →
    (∀ a, f a < T.len x ∧ P.height x (f a) = F.cap (K+1)) → False

abbrev full (_T : Table R D P F K n) (x : Old V) (i : Num V) :=
  normal R D H P.height x (R.S i)

def start (x : Old V) (i : Num V) (b : ℕ) := offset R D T.names T.test b x (R.S i)

def segment (x : Old V) (i : Num V) (a : Fin (K+1)) :=
  F.slot R (T.full x i) (K-a.val) (T.start x i (K-a.val))

def numeral (_T : Table R D P F K n) := num H

theorem numStrict : StrictMono T.numeral :=
  fun _ _ l => (R5WPool.cast_order R T.names).lt_iff_lt.mp (R5WRegister.inc H l)

theorem finite {s : Num V} {m : ℕ} (h : s < T.numeral (m+1)) :
    ∃ a : Fin (m+1), T.numeral a.val = s := by
  have step (a : ℕ) : R.S (T.numeral a) = T.numeral (a+1) := bump_eq T.names R a
  induction m with
  | zero =>
    rw [← step,lt_next] at h
    refine ⟨0,le_antisymm (le_of_not_gt fun l => ?_) h⟩
    exact (PacketTower.zero H).choose_spec.2 s.val (R5WPool.cast_order R T.names l)
  | succ m ih =>
    rw [← step,lt_next] at h
    rcases h.eq_or_lt with e|l
    · exact ⟨Fin.last _,e.symm⟩
    obtain ⟨a,g⟩ := ih l
    exact ⟨a.castSucc,g⟩

def sheet (x : Old V) (i : Num V) : Fin (n+2) :=
  if h : T.start x i K < T.numeral (n+2) then (T.finite h).choose else 0

variable {T}

theorem Row.prefix (h : T.Row x) (l : i < T.len x) :
    R5WPrices.Reads R D (col R H x) (P.height x) (R.S i) :=
  h.read.short ((R5WBlocks.next R).mpr l)

theorem Row.start (h : T.Row x) (l : i < T.len x) (b : ℕ) :
    F.Start (T.full x i) b (T.start x i b) := by
  have w := (start_exists R D T.names T.test b x (R.S i)).choose_spec
  exact fun t => ⟨w.2 t,fun g => lt_of_not_ge fun e => w.1 (g.trans ((h.prefix l).anti e))⟩

theorem source (a : T.full x i j ≠ ⊥) :
    ∃ t, t < R.S i ∧ keep R D (col R H x) (R.S i) t ∧
      count R D (col R H x) (R.S i) t = j ∧ T.full x i j = ↑(P.height x t) := by
  unfold full normal word at a
  split at a
  · next g =>
    obtain ⟨t,v,p,e⟩ := R5WPrices.pos R D g
    exact ⟨t,v,p,e,by rw [← e]; exact at_keep R D (P.height x) v p⟩
  exact (a rfl).elim

theorem Row.bound (h : T.Row x) (l : i < T.len x) {s : Num V} (a : T.full x i s ≠ ⊥) :
    F.lo 0 ≤ T.full x i s ∧ T.full x i s ≤ F.lo (K+1) := by
  obtain ⟨t,v,_,_,e⟩ := source a
  have b := h.bounds t (v.trans_le ((R5WBlocks.next R).mpr l))
  rw [e]
  exact ⟨WithBot.coe_le_coe.mpr b.1,WithBot.coe_le_coe.mpr b.2⟩

theorem Row.top (h : T.Row x) (l : i < T.len x) (s : Num V) :
    s < T.start x i K ↔ T.full x i s = F.lo (K+1) := by
  rw [h.start l K s]
  exact ⟨fun a => le_antisymm (h.bound l (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le a))).2 a,
    fun e => e.ge⟩

theorem Row.limit (h : T.Row x) (l : i < T.len x) : T.start x i K < T.numeral (n+2) := by
  by_contra! bad
  have src (a : Fin (n+2)) := source (T := T) (x := x) (i := i) (j := T.numeral a.val)
    (show T.full x i (T.numeral a.val) ≠ ⊥ by
      rw [(h.top l _).mp ((T.numStrict a.isLt).trans_le bad)]; exact WithBot.coe_ne_bot)
  apply h.tops (fun a => (src a).choose)
  · intro a b e
    have q := (src a).choose_spec.2.2.1
    have r := (src b).choose_spec.2.2.1
    exact lt_of_not_ge fun g => (T.numStrict (Fin.lt_def.mp e)).not_ge
      (r.symm.trans_le (((maxima D).mono R _ g).trans_eq q))
  intro a
  obtain ⟨u,_,_,v⟩ := (src a).choose_spec
  exact ⟨u.trans_le ((R5WBlocks.next R).mpr l),WithBot.coe_eq_coe.mp
    (v.symm.trans ((h.top l _).mp ((T.numStrict a.isLt).trans_le bad)))⟩

theorem Row.sheet_eq (h : T.Row x) (l : i < T.len x) :
    T.numeral (T.sheet x i).val = T.start x i K := by
  rw [sheet,dif_pos (h.limit l)]
  exact (T.finite (h.limit l)).choose_spec

/-- 真实位置的段字，起点按整词计。低于本段及右侧填充均读成底。 -/
theorem Row.entry (h : T.Row x) (l : i < T.len x) (a : Fin (K+1)) (s : Num V) (c : C) :
    T.segment x i a s = ↑c ↔ ∃ z : A,
      T.full x i (R5WInternal.add R (T.start x i (K-a.val)) s) = ↑z ∧
      z ∈ Set.Ico (F.cap (K-a.val)) (F.cap (K-a.val+1)) ∧ F.strip (K-a.val) z = c := by
  let b := K-a.val
  let t := R5WInternal.add R (T.start x i b) s
  have small : T.full x i t < F.lo (b+1) := by
    apply lt_of_not_ge
    rw [← h.start l b t]
    exact ((show R5WInternal.add R (T.start x i b) R.zero = T.start x i b from
      (PA.numbers R.toRaw).add_zero _).symm.trans_le ((shift_strict R _).monotone (zero_le R s))).not_gt
  unfold segment Alphabet.slot Alphabet.extract
  constructor
  · intro e
    split at e
    · next p =>
      obtain ⟨z,r⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le p))
      refine ⟨z,r.symm,⟨WithBot.coe_le_coe.mp (p.trans_eq r.symm),WithBot.coe_lt_coe.mp (r.trans_lt small)⟩,?_⟩
      rw [← r,WithBot.map_coe] at e
      exact WithBot.coe_eq_coe.mp e
    exact (WithBot.bot_ne_coe e).elim
  rintro ⟨z,e,g,rfl⟩
  rw [e,if_pos (show F.lo (K-a.val) ≤ ↑z from WithBot.coe_le_coe.mpr g.1),WithBot.map_coe]

theorem Row.decreasing (h : T.Row x) (l : i < T.len x) (a : Fin (K+1)) :
    Antitone (T.segment x i a) := by
  intro s t st
  by_cases e : T.segment x i a t = ⊥
  · rw [e]; exact bot_le
  obtain ⟨c,eq⟩ := WithBot.ne_bot_iff_exists.mp e
  obtain ⟨z,r,g,rfl⟩ := (h.entry l a t c).mp eq.symm
  have w := (h.prefix l).anti ((shift_strict R (T.start x i (K-a.val))).monotone st)
  have b : F.lo (K-a.val) ≤ T.full x i (R5WInternal.add R (T.start x i (K-a.val)) s) :=
    (WithBot.coe_le_coe.mpr g.1).trans (r.ge.trans w)
  obtain ⟨y,f⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le b))
  have q : T.segment x i a s = ↑(F.strip (K-a.val) y) := by
    unfold segment Alphabet.slot Alphabet.extract
    rw [if_pos b,← f,WithBot.map_coe]
  obtain ⟨u,o,p,v⟩ := (h.entry l a s _).mp q
  rw [← eq,q,← v,WithBot.coe_le_coe]
  exact (F.mono _).monotoneOn g p (WithBot.coe_le_coe.mp (r.symm.trans_le (w.trans_eq o)))

theorem ended (T : Table R D P F K n) (x : Old V) (i : Num V) (a : Fin (K+1)) :
    ∀ s, size R D H x (R.S i) ≤ s → T.segment x i a s = ⊥ := by
  intro s e
  unfold segment Alphabet.slot Alphabet.extract full
  rw [R5WPrices.form,if_neg (e.trans (shift_ge R _ s)).not_gt]
  simp [Alphabet.lo]

end Table
end
end R5HighPrice
