import R5WPricesCatalogue

/-! 对旧记录和物理下标的局部条件，在一个固定位置对实际换名字形择小。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WLetterMin
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WKeys Classical
open HeadClock R5WDescent R5WPrices
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  (names : BareRun.Named H)

abbrev Point (V : ℕ → U → U → Prop) := Old V × Num V

def Low (H : HeadData V) (p : Point V → Prop) := ∀ {Y : Type} {Δ : Set (Y → U)}
  {r : Y → Old V} {i : Y → Num V}, Term H Δ (old ∘ r) → Term H Δ (nat ∘ i) →
    Def H Δ (fun y => p (r y, i y))

def Numeric (H : HeadData V) (f : Point V → Num V) := ∀ {Y : Type} {Δ : Set (Y → U)}
  {r : Y → Old V} {i : Y → Num V}, Term H Δ (old ∘ r) → Term H Δ (nat ∘ i) →
    Calc H Δ (fun y => f (r y, i y))

variable {p : Point V → Prop} {f : Point V → Num V}

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem existsPoint {P : X → Point V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map H Δ Γ π →
      ∀ r : Y → Old V, Term H Δ (old ∘ r) → ∀ i : Y → Num V, Term H Δ (nat ∘ i) →
      Def H Δ (fun y => P (π y) (r y,i y))) : Def H Γ (fun x => ∃ z, P x z) := by
  simp only [Prod.exists]
  refine Safe.exOld H ?_
  intro Y Δ π m r t
  refine Safe.exN H ?_
  intro Z Θ ρ v i a
  exact h (π ∘ ρ) (m.trans v) (r ∘ ρ) (v.term t) i a

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem filter (sm : Low H p) (q : Numeric H f) (n : Num V) :
    Low H (fun z => p z ∧ f z = n) := by
  intro Y Δ r i a b
  exact (sm a b).and (Eval.num_eq (q a b) (Eval.constant H n))

include R names in
theorem leastNumber (sm : Low H p) (ne : ∃ z, p z) (q : Numeric H f) :
    ∃ z, p z ∧ ∀ w, p w → f z ≤ f w := by
  have t : Def H {nat} (fun x => ∃ z, p z ∧ f z = x) := by
    refine existsPoint ?_
    intro Y Δ π m r a i b
    have h : Term H {nat} (nat (V := V)) := .inl rfl
    exact (sm a b).and (Eval.num_eq (q a b) (Eval.number H (a := π) (m.term h)))
  obtain ⟨z,h⟩ := ne
  obtain ⟨_,⟨w,u,rfl⟩,l⟩ := leastNum H t.forget ⟨_,z,h,rfl⟩
  exact ⟨w,u,fun v g => le_of_not_gt fun b => l _ ((num_order names _ _ R.less).mpr b) ⟨v,g,rfl⟩⟩

include names in
theorem leastInk (sm : Low H p) (ne : ∃ z, p z) (q : Numeric H f) :
    ∃ z, p z ∧ ∀ w, p w → ink R H z.1 (f z) ≤ ink R H w.1 (f w) := by
  have t : Def H {mark} (fun x : O H => ∃ z, p z ∧ ink R H z.1 (f z) = x) := by
    refine existsPoint ?_
    intro Y Δ π m r a i b
    have h : Term H {mark} (mark (H := H)) := .inl rfl
    refine (sm a b).and ?_
    apply Def.comp (ink_test R names a (q a b)) (fun y => (y,π y))
    rintro _ (rfl|⟨⟨g,s⟩,rfl⟩)
    · exact m.term h
    exact .inl s
  obtain ⟨z,h⟩ := ne
  obtain ⟨_,⟨w,u,rfl⟩,l⟩ := HullTriangle.least_ord t.forget ⟨_,z,h,rfl⟩
  exact ⟨w,u,fun v g => le_of_not_gt fun b => l _ b ⟨v,g,rfl⟩⟩

include names in
theorem leastGlyph (sm : Low H p) (ne : ∃ z, p z) (q : Numeric H f) :
    ∃ z, p z ∧ ∀ w, p w → glyph R H z.1 (f z) ≤ glyph R H w.1 (f w) := by
  let a := fun z => R.left (f z)
  let b := fun z => R5WHistory.diff R (R.pair (R.right (f z)) (phys R (address R H z.1)))
  have la : Numeric H a := fun x i => apply_test R names Raw.PR.id.left (q x i)
  have lb : Numeric H b := by
    intro Y Δ r i x j
    have h := (Safe.column_read R names phys_pr).comp (Θ := Δ) r (by rintro _ rfl; exact x)
    exact apply_test R names R5WHistory.diff_pr (pair_test R names (apply_test R names Raw.PR.id.right (q x j)) h)
  have lr : Numeric H (fun z => R.right (f z)) := fun x i => apply_test R names Raw.PR.id.right (q x i)
  obtain ⟨x,h,l⟩ := leastNumber R names sm ne la
  have pa : Low H (fun z => p z ∧ a z = a x) := filter sm la (a x)
  obtain ⟨y,hy,k⟩ := leastNumber R names (p := fun z => p z ∧ a z = a x) pa ⟨x,h,rfl⟩ lb
  obtain ⟨z,⟨⟨hz,ea⟩,eb⟩,m⟩ := leastInk R names (p := fun z => (p z ∧ a z = a x) ∧ b z = b y) (f := fun z => R.right (f z)) (filter (p := fun z => p z ∧ a z = a x) pa lb (b y)) ⟨y,hy,rfl⟩ lr
  refine ⟨z,hz,fun w hw => le_of_not_gt fun t => ?_⟩
  rw [Prod.Lex.lt_iff] at t
  rcases t with t|⟨e,t⟩
  · rw [Prod.Lex.lt_iff] at t
    rcases t with t|⟨e,t⟩
    · exact (l w hw).not_gt (lt_of_lt_of_eq t ea)
    exact (k w ⟨hw,Eq.trans e ea⟩).not_gt (lt_of_lt_of_eq t eb)
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj (congrArg ofLex e)
  exact (m w ⟨⟨hw,e₁.trans ea⟩,e₂.trans eb⟩).not_gt t

/-- 读取原高的先序词，越界补底。 -/
def stream (H : HeadData V) (d : Nat) (z : Point V) :=
  tapeAt R H z.1 (rise R (address R H z.1) z.2) (span H d)

include names in
theorem leastAt (sm : Low H p) (ne : ∃ z, p z) (d : Nat) (k : Num V) :
    ∃ z, p z ∧ ∀ w, p w → stream R H d z k ≤ stream R H d w k := by
  by_cases e : ∃ z, p z ∧ stream R H d z k = ⊥
  · obtain ⟨z,h,t⟩ := e
    exact ⟨z,h,fun _ _ => t.le.trans bot_le⟩
  let m := add R (span H d) k
  let t := fun z : Point V => rise R (address R H z.1) z.2
  have pos (z) (h : p z) : m < len R (t z) := by
    by_contra l
    exact e ⟨z,h,if_neg l⟩
  have r : Numeric H (fun z => get R (t z) m) := by
    intro Y Δ x i u v
    exact get_test R names (rise_test R names u (Eval.number H (a := i) v)) (Eval.constant H m)
  obtain ⟨z,h,l⟩ := leastGlyph R names (f := fun z => get R (t z) m) sm ne r
  refine ⟨z,h,fun w g => ?_⟩
  unfold stream tapeAt text
  rw [if_pos (pos z h),if_pos (pos w g),WithBot.coe_le_coe]
  exact l w g
end
end R5WLetterMin
