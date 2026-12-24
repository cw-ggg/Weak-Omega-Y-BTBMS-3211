import CoverRows

/-! The ordinary cut contract mentions only rows and numerical keys. Its local
    head requirements are lifted to all paths, including repeated seams. -/
set_option autoImplicit false
namespace WeakE.Cover
open OmegaY.Expansion

variable {D x c n b i j p : Nat} {q : Key D} {X Y : Segment}

def Bounded (q : Key D) (p : Nat) : Prop :=
  q 0 ≠ ⊤ ∧ ∀ i v, q i = WithTop.some v → v ≤ p

theorem Bounded.mono (h : Bounded q p) (l : p ≤ j) : Bounded q j :=
  ⟨h.1, fun i v e => (h.2 i v e).trans l⟩

def slide (x c b : Nat) : Nat → Nat := copiedKeyColumn c (b * (x - c))

def rename (f : Nat → Nat) (q : Key D) : Key D := toLex fun i => WithTop.map f (q i)

theorem slide_zero (x c : Nat) : slide x c 0 = id := by
  ext v
  simp [slide, copiedKeyColumn]

theorem rename_id (q : Key D) : rename id q = q := by
  funext v
  simp [rename]

theorem fixed (h : Bounded q p) (l : p < c) : rename (slide x c b) q = q := by
  apply funext
  intro i
  change WithTop.map (slide x c b) (q i) = q i
  cases e : q i using WithTop.recTopCoe with
  | top => rfl
  | coe v => simp [slide, copiedKeyColumn, (h.2 i v e).trans_lt l]

theorem Reach.trans (a : Reach X q i j) (d : Reach X q j p) : Reach X q i p := by
  induction a with
  | one h => exact .cons h d
  | cons h _ ih => exact .cons h (ih d)

/-- No source diagrams or ranks occur in these requirements.
    A seam may keep the requested old head or return to the preceding seam.
    For a low request only its first head has to be recovered at the new seam. -/
structure Cut (D : Nat) (X Y : Segment) (x c n : Nat) (β : List Letter) : Prop where
  left : c < x
  size : Y.val.columns.length = x + n * (x - c)
  shape : Shape Y
  keep : ∀ i, i < x → Y.val.columns[i]? = X.val.columns[i]?
  inside : ∀ b, b < n → ∀ i j (q : Key D), c < i → i < x → Bounded q j → Hop X i j q →
    Hop Y (slide x c (b+1) i) (slide x c (b+1) j) (rename (slide x c (b+1)) q)
  seam : ∀ b, b < n → ∀ j (q : Key D), Bounded q j → Hop X c j q →
    Hop Y (x + b*(x-c)) j q ∨ Hop Y (x + b*(x-c)) (slide x c b c) q
  low : ∀ b, b < n → ∀ p (q : Key D), c ≤ p → Bounded q p → code q < β → Reach X q x p →
    Hop Y (x + b*(x-c)) (slide x c b p) (rename (slide x c b) q) ∨
      ∃ j, j < x ∧ Hop Y (x + b*(x-c)) (slide x c b j) (rename (slide x c b) q) ∧
        Reach X q j p

/-- A threshold can be the code of a control edge, or the one-letter price of
    `F[D]`. The same rule then supplies the initial strict drop. -/
def Control (X : Segment) (x c : Nat) (β : List Letter) : Prop :=
  WordPrice.Desc β ∧ (∀ a ∈ β, a ≠ ⊥ ∧ Valid (c+1) a) ∧ β ≠ [] ∧
    Relation.TransGen (fun s t => Head X s t β) x c

theorem control_code (bd : Bounded q c) (path : Reach X q x c) : Control X x c (code q) := by
  refine ⟨code_desc q, ?_, by simp [code], path.route⟩
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  refine ⟨WithBot.coe_ne_bot, ?_⟩
  change q i = ⊤ ∨ q i < (↑(c+1) : WithTop Nat)
  by_cases h : q i = ⊤
  · exact .inl h
  obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp h
  exact .inr (hv.symm.trans_lt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_of_le (bd.2 _ v hv.symm))))

/-- Only the positive ordinary construction. Every request in `low` comes
    from the old rows. At fixed width the bounded keys form a finite set. -/
def MakeCut (D : Nat) : Prop :=
  ∀ (X : Segment) (x c n : Nat) (β : List Letter), Shape X → X.val.columns.length = x + 1 →
    c < x → 0 < n → Control X x c β → ∃ Y, prior Y X ∧ Cut D X Y x c n β

variable {β : List Letter} (cut : Cut D X Y x c n β)
include cut

theorem Cut.inheritHead (hb : b ≤ n) (bd : Bounded q p) (h : Hop X c p q) :
    Reach Y q (slide x c b c) p := by
  induction b with
  | zero =>
    simpa [slide, copiedKeyColumn] using (Reach.one (h.copy (cut.keep c cut.left)))
  | succ b ih =>
    have eq : slide x c (b+1) c = x + b*(x-c) := by
      rw [slide, copiedKeyColumn, if_neg (lt_irrefl _), Nat.add_mul, Nat.one_mul]
      have := cut.left
      omega
    rw [eq]
    rcases cut.seam b hb p q bd h with direct | prev
    · exact .one direct
    · exact .cons prev (ih (Nat.le_of_succ_le hb))

theorem Cut.copyHead (hb : b ≤ n) (hi : i < x) (bd : Bounded q p) (h : Hop X i p q) :
    Reach Y (rename (slide x c b) q) (slide x c b i) (slide x c b p) := by
  rcases lt_trichotomy i c with l | e | r
  · rw [fixed bd (h.1.trans l)]
    simpa [slide, copiedKeyColumn, l, h.1.trans l] using (Reach.one (h.copy (cut.keep _ hi)))
  · subst i
    rw [fixed bd h.1, show slide x c b p = p from if_pos h.1]
    exact cut.inheritHead hb bd h
  · cases b with
    | zero =>
      rw [slide_zero, rename_id]
      exact .one (h.copy (cut.keep _ hi))
    | succ b => exact .one (cut.inside b hb i p q r hi bd h)

theorem Cut.copyPath (hb : b ≤ n) (hi : i < x) (bd : Bounded q p) (path : Reach X q i p) :
    Reach Y (rename (slide x c b) q) (slide x c b i) (slide x c b p) := by
  induction path with
  | one h => exact cut.copyHead hb hi bd h
  | cons h t ih =>
    exact (cut.copyHead hb hi (bd.mono t.lt.le) h).trans (ih (h.1.trans hi) bd)

theorem Cut.lowPath (hb : b < n) (hp : c ≤ p) (bd : Bounded q p) (lt : code q < β)
    (path : Reach X q x p) : Reach Y (rename (slide x c b) q) (x + b*(x-c)) (slide x c b p) := by
  rcases cut.low b hb p q hp bd lt path with h | ⟨j,hj,h,t⟩
  · exact .one h
  · exact .cons h (cut.copyPath hb.le hj bd t)

#print axioms fixed
#print axioms control_code
#print axioms Cut.inheritHead
#print axioms Cut.copyHead
#print axioms Cut.copyPath
#print axioms Cut.lowPath
end WeakE.Cover
