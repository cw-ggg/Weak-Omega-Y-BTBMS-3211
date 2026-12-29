import R5HighLowCode

/-! 在 CoverRows、CoverCut 的逐头比较上加入固定带。 -/
set_option autoImplicit false
namespace R5HighLow
open WeakE WeakE.Cover OmegaY.Expansion
variable {D x c n b i j p : Nat} {q r : Price D} {X Y : Segment}

def Toll (x : Segment) (i p : Nat) (q : Price D) : Prop := Head x i p (cost q)

inductive Chain (x : Segment) (q : Price D) : Nat → Nat → Prop
  | one {i p : Nat} (h : Toll x i p q) : Chain x q i p
  | cons {i j p : Nat} (h : Toll x i j q) (tail : Chain x q j p) : Chain x q i p

theorem Chain.route (h : Chain X q i p) :
    Relation.TransGen (fun s t => Head X s t (cost q)) i p := by
  induction h with
  | one h => exact .single h
  | cons h _ ih => exact .head h ih

theorem Toll.weaken (h : Toll X i p q) (le : cost r ≤ cost q) : Toll X i p r := by
  obtain ⟨l,c,s,w,a,e,d,v,f,b⟩ := h
  exact ⟨l,c,s,w,a,e,d,v,f,le.trans b⟩

theorem Chain.weaken (h : Chain X q i p) (le : cost r ≤ cost q) : Chain X r i p := by
  induction h with
  | one h => exact .one (h.weaken le)
  | cons h _ ih => exact .cons (h.weaken le) ih

theorem Chain.lt (h : Chain X q i p) : p < i := by
  induction h with
  | one h => exact h.1
  | cons h _ ih => exact ih.trans h.1

theorem Toll.copy (h : Toll X i p q) (e : Y.val.columns[i]? = X.val.columns[i]?) : Toll Y i p q := by
  obtain ⟨l,c,s,w,a,b,d,v,f,t⟩ := h
  exact ⟨l,c,s,w,a,e.trans b,d,v,f,t⟩

theorem Chain.copy (h : Chain X q i p) (e : ∀ j, j ≤ i → Y.val.columns[j]? = X.val.columns[j]?) :
    Chain Y q i p := by
  induction h with
  | one h => exact .one (h.copy (e _ le_rfl))
  | cons h _ ih => exact .cons (h.copy (e _ le_rfl)) (ih fun j l => e j (l.trans h.1.le))

theorem Chain.trans (a : Chain X q i j) (d : Chain X q j p) : Chain X q i p := by
  induction a with
  | one h => exact .cons h d
  | cons h _ ih => exact .cons h (ih d)

/-- No source diagrams or ranks occur in these requirements.
    A seam may keep the requested old head or return to the preceding seam.
    For a low request only its first head has to be recovered at the new seam. -/
structure Slice (D : Nat) (X Y : Segment) (x c n : Nat) (β : List Letter) : Prop where
  left : c < x
  size : Y.val.columns.length = x + n * (x - c)
  shape : Shape Y
  keep : ∀ i, i < x → Y.val.columns[i]? = X.val.columns[i]?
  inside : ∀ b, b < n → ∀ i j (q : Price D), c < i → i < x → Bound q j → Toll X i j q →
    Toll Y (slide x c (b+1) i) (slide x c (b+1) j) (shifted (slide x c (b+1)) q)
  seam : ∀ b, b < n → ∀ j (q : Price D), Bound q j → Toll X c j q →
    Toll Y (x + b*(x-c)) j q ∨ Toll Y (x + b*(x-c)) (slide x c b c) q
  low : ∀ b, b < n → ∀ p (q : Price D), c ≤ p → Bound q p → cost q < β → Chain X q x p →
    Toll Y (x + b*(x-c)) (slide x c b p) (shifted (slide x c b) q) ∨
      ∃ j, j < x ∧ Toll Y (x + b*(x-c)) (slide x c b j) (shifted (slide x c b) q) ∧
        Chain X q j p

theorem control_cost (bd : Bound q c) (path : Chain X q x c) : Control X x c (cost q) :=
  ⟨cost_desc q,cost_valid bd (Nat.lt_succ_self c),cost_ne _,path.route⟩

variable {β : List Letter} (cut : Slice D X Y x c n β)
include cut

theorem Slice.inheritHead (hb : b ≤ n) (bd : Bound q p) (h : Toll X c p q) :
    Chain Y q (slide x c b c) p := by
  induction b with
  | zero =>
    simpa [slide, copiedKeyColumn] using (Chain.one (h.copy (cut.keep c cut.left)))
  | succ b ih =>
    have eq : slide x c (b+1) c = x + b*(x-c) := by
      rw [slide, copiedKeyColumn, if_neg (lt_irrefl _), Nat.add_mul, Nat.one_mul]
      have := cut.left
      omega
    rw [eq]
    rcases cut.seam b hb p q bd h with direct | prev
    · exact .one direct
    · exact .cons prev (ih (Nat.le_of_succ_le hb))

theorem Slice.copyHead (hb : b ≤ n) (hi : i < x) (bd : Bound q p) (h : Toll X i p q) :
    Chain Y (shifted (slide x c b) q) (slide x c b i) (slide x c b p) := by
  rcases lt_trichotomy i c with l | e | r
  · rw [frozen bd (h.1.trans l)]
    simpa [slide, copiedKeyColumn, l, h.1.trans l] using (Chain.one (h.copy (cut.keep _ hi)))
  · subst i
    rw [frozen bd h.1, show slide x c b p = p from if_pos h.1]
    exact cut.inheritHead hb bd h
  · cases b with
    | zero =>
      rw [slide_zero, shifted_id]
      exact .one (h.copy (cut.keep _ hi))
    | succ b => exact .one (cut.inside b hb i p q r hi bd h)

theorem Slice.copyPath (hb : b ≤ n) (hi : i < x) (bd : Bound q p) (path : Chain X q i p) :
    Chain Y (shifted (slide x c b) q) (slide x c b i) (slide x c b p) := by
  induction path with
  | one h => exact cut.copyHead hb hi bd h
  | cons h t ih =>
    exact (cut.copyHead hb hi (bd.mono t.lt.le) h).trans (ih (h.1.trans hi) bd)

theorem Slice.lowPath (hb : b < n) (hp : c ≤ p) (bd : Bound q p) (lt : cost q < β)
    (path : Chain X q x p) : Chain Y (shifted (slide x c b) q) (x + b*(x-c)) (slide x c b p) := by
  rcases cut.low b hb p q hp bd lt path with h | ⟨j,hj,h,t⟩
  · exact .one h
  · exact .cons h (cut.copyPath hb.le hj bd t)

end R5HighLow
