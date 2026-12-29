import R5HighPrice
import R5HighCheckPrefix

/-! 把普通列的数字检验转成冻结重标后的价格假设。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5HighPrice
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open R5WPrices R5WKeys R5WCode R5WInternal R5WFreeze Classical
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (M : RawModel W)
  {d : ℕ} (D : Decoder d) (K n : ℕ)

structure RawRow (b c : N) : Prop where
  bound : ∀ i < len M c, W (indexOf D.compare.program) (val M c i) (cap M b (K+1)) ∨
    val M c i = cap M b (K+1)
  tops : ∀ f : Fin (n+2) → N, StrictMono f →
    (∀ a, f a < len M c ∧ val M c (f a) = cap M b (K+1)) → False

open Encodable Denumerable R4Validity R5WColors
open scoped R5WCode

theorem standardRow (b : ℕ) (c : BTBMS.Column) (h : R5HighCheck.Row (K+1) (n+1) b c) :
    RawRow StdM D K n b (encode (col c)) := by
  have atPos (i : ℕ) (l : i < c.length) :
      val StdM (encode (col c)) i = encode (enc c[i].2) := by
    rw [val,get_col _ _ (by simpa [R4Validity.entries] using l)]
    change StdM.right (StdM.pair _ (encode ((col c).entries[i]'_).2)) = _
    rw [StdM.right_pair]
    simp [R4Validity.entries,R4Validity.cell]
  constructor
  · intro i l
    have a : i < c.length := by simpa [len_col,R4Validity.entries] using l
    have v := h.1 c[i] (List.getElem_mem a)
    rw [← stack_key b,le_iff_lt_or_eq] at v
    rw [atPos i a,R5WInternal.cap_std,D.compare.std,precedes,ofNat_encode,ofNat_encode]
    rcases v with lt|eq
    · exact .inl ((R4Validity.lt_iff _ _).mpr ((BTBMS.relKey_lt_iff ..).mp lt))
    exact .inr (congrArg (fun X => encode (enc X)) (BTBMS.relKey_injective b eq))
  intro f inc t
  apply h.no_extra f inc
  intro a
  obtain ⟨l,v⟩ := t a
  have u : f a < c.length := by simpa [len_col,R4Validity.entries] using l
  rw [atPos _ u,R5WInternal.cap_std,capWord,encode_injective.eq_iff,enc_injective.eq_iff] at v
  simp [R5HighCheck.keys,List.getElem?_eq_getElem u,v,stack_key]

variable {U A C J : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {D K n} [LinearOrder A] [LinearOrder C] [LinearOrder J]
  {P : Parts H A J} {d₀ : TextOrder R H A}
  (s : R5WPrices.Sound R D) (ok : Complete R d₀ P) (names : BareRun.Named H)
  (b : R5WKeys.Checked R D) (t : Trim d₀ (pureZero s names) C)

include ok in
def physicalTable (K n : ℕ) : Table R D P t.alpha K n where
  names := names
  len := lengthAt R H
  test := caps_of_text R P t.alpha d₀ ok (fun j => by rw [t.cap_eq]; exact ⟨_,_,rfl⟩) names

include ok b in
theorem physicalRow {x : Old V} (ord : R5WPrices.Ordered R H x)
    (logged : ∀ i < lengthAt R H x, Logged R H x (val R (R5WPrices.col R H x) i))
    (raw : RawRow R D K n (baseAt R H x) (R5WPrices.col R H x)) :
    (physicalTable s ok names t K n).Row x := by
  have compare (i) (l : i < lengthAt R H x) :
      P.height x i ≤ t.alpha.cap (K+1) ∧
      (P.height x i = t.alpha.cap (K+1) →
        val R (R5WPrices.col R H x) i = R5WInternal.cap R (baseAt R H x) (K+1)) := by
    rw [t.cap_eq,ok.top,← cap_equal s names d₀ x]
    change d₀.weight x (expr R (val R (R5WPrices.col R H x) i)) ≤ _ ∧ _
    rcases raw.bound i l with lt|eq
    · have a := weight_lt s ord d₀ (logged i l) (cap_logged s x _) lt
      exact ⟨a.le,fun e => (a.ne e).elim⟩
    rw [eq]; exact ⟨le_rfl,fun _ => rfl⟩
  refine ⟨R5WPrices.read s ok ord logged,fun i l => ⟨?_,(compare i l).1⟩,?_⟩
  · have a := zero_at s ok names b t x i
    exact (eq_or_ne _ _).elim (fun e => (a.1 e).ge) (fun e => (a.2 e).le)
  intro f inc u
  exact raw.tops f inc (fun a => ⟨(u a).1,(compare _ (u a).1).2 (u a).2⟩)

include ok b in
theorem blank_iff {x : Old V} {i : Num V} (l : i < lengthAt R H x) :
    (physicalTable s ok names t K n).blank x i ↔ i < clear R names x := by
  have w := (stop_at R names x).choose_spec
  constructor
  · intro p
    apply lt_of_not_ge
    intro e
    apply w.1
    refine ⟨e.trans_lt l,?_⟩
    by_contra h
    exact ((zero_at s ok names b t x _).2 h).ne (p _ ((R5WBlocks.lt_next R).mpr e)).symm
  intro e j u
  have v := ((R5WBlocks.lt_next R).mp u).trans_lt e
  exact (zero_at s ok names b t x _).1 (w.2 _ ((num_order names _ _ R.less).mpr v)).2

end
end R5HighPrice
