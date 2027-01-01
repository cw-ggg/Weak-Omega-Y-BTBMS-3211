import R5ZHZYCoverPrice
/-! 从真实两槽的低槽坐标构造整词的有限块坐标。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZHZYCover.Price
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second
open R5WPrices R5WCode R5WChanges HeadClock R5WChart
noncomputable section
variable {N A : Type} [LinearOrder N] [LinearOrder A] {m b : ℕ} {S e : A}
  {u v : N → WithBot A}

namespace Shape
variable (a : Shape m b S e u) (d : Shape m b S e v)

def endSize (h : a.high.length = m) : Fin (b+1) :=
  ⟨(a.rest h).choose.length,Nat.lt_succ_of_le (a.rest h).choose_spec.2.1⟩

include a d in
theorem high_lt {i : N} (same : ∀ j < i, u j = v j) (lt : u i < v i) (h : v i = ↑S) :
    a.high.length < d.high.length := by
  have l : u i < ↑S := lt.trans_eq h
  have fresh : i ∉ a.high := fun g => l.ne ((a.exactHigh _).mp g)
  apply (a.once.cons fresh).length_le_of_subset
  intro j g
  apply (d.exactHigh _).mpr
  rcases List.mem_cons.mp g with rfl|t
  · exact h
  have eq := (a.exactHigh _).mp t
  have jlt : j < i := lt_of_not_ge fun w => l.not_ge (eq.symm.trans_le (a.anti w))
  exact (same _ jlt).symm.trans eq

include a d in
theorem high_eq {i : N} (same : ∀ j < i, u j = v j) (l : u i < ↑S) (r : v i < ↑S) :
    a.high.length = d.high.length := by
  have eq (j) : j ∈ a.high ↔ j ∈ d.high := by
    rw [a.exactHigh,d.exactHigh]
    rcases lt_or_ge j i with g|g
    · rw [same j g]
    exact iff_of_false (fun h => l.not_ge (h.symm.trans_le (a.anti g)))
      (fun h => r.not_ge (h.symm.trans_le (d.anti g)))
  exact le_antisymm (a.once.length_le_of_subset (fun _ => (eq _).mp))
    (d.once.length_le_of_subset (fun _ => (eq _).mpr))

theorem tail_lt (au : a.high.length = m) (dv : d.high.length = m)
    {i : N} (same : ∀ j < i, u j = v j) (lt : u i < v i) (r : v i < ↑S) :
    a.endSize au < d.endSize dv := by
  obtain ⟨o,_,left,le⟩ := (a.rest au).choose_spec
  obtain ⟨_,_,right,re⟩ := (d.rest dv).choose_spec
  have hit := (right i).mpr ⟨ne_bot_of_gt lt,r⟩
  have no : i ∉ (a.rest au).choose := fun p => lt.ne ((le i p).trans (re i hit).symm)
  have bot : u i = ⊥ := by_contra fun h => no ((left i).mpr ⟨h,lt.trans r⟩)
  apply (o.cons no).length_le_of_subset
  intro j g
  rcases List.mem_cons.mp g with rfl|t
  · exact hit
  have h := (left _).mp t
  have l : j < i := lt_of_not_ge fun q => h.1 (le_bot_iff.mp ((a.anti q).trans_eq bot))
  rw [right,← same j l];exact h

abbrev Block (m b : ℕ) (B : Type) := Lex (Sum (Lex (Fin m × B)) (Fin (b+1)))

def code {B : Type} (p : B) : Block m b B :=
  if h : a.high.length < m then toLex (.inl (toLex (⟨_,h⟩,p)))
  else toLex (.inr (a.endSize (le_antisymm a.quota (le_of_not_gt h))))

variable {B : Type} [LinearOrder B] {p q : B}

theorem next (l : a.high.length < d.high.length) : a.code p < d.code q := by
  rw [code,dif_pos (l.trans_le d.quota),code]
  split
  · exact Sum.Lex.inl_lt_inl_iff.mpr (Prod.Lex.left _ _ (show (⟨_,l.trans_le d.quota⟩ : Fin m) < _ from l))
  exact Sum.Lex.inl_lt_inr _ _

theorem within (eq : a.high.length = d.high.length) (low : a.high.length < m) (lt : p < q) :
    a.code p < d.code q := by
  have low' := eq ▸ low
  rw [code,dif_pos low,code,dif_pos low']
  apply Sum.Lex.inl_lt_inl_iff.mpr
  rw [show (⟨_,low⟩ : Fin m) = ⟨_,low'⟩ from Fin.ext eq]
  exact Prod.Lex.right _ lt

end Shape

variable {U C B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {D : Decoder 1} [LinearOrder C] [LinearOrder B]
  {P : R5WKeys.Parts H A B} {F : Alphabet A C} {Y : Rows H}
  (a : Audit R D P F Y)

def Quota (m b : ℕ) := ∀ x : Y.Occ, Nonempty
  (Prefix m b (F.cap 1) (F.cap 0) (P.height x.val.1) (R.S x.val.2))

def shapes (s : Quota (R := R) (Y := Y) (F := F) (P := P) m b) (x : Y.Occ) :
    Shape m b (F.cap 1) (F.cap 0) (a.full x) :=
  (compress (a.read x) (Classical.choice (s x)) (F.strict Nat.zero_lt_one)).choose

variable (s : Quota (R := R) (Y := Y) (F := F) (P := P) m b)
  (pi : (Num V → WithBot C) → O H)

def index (x : Y.Occ) : Shape.Block m b (O H) :=
  (shapes a s x).code (pi (a.tails x 1))

/-- 只比较同块中实付的低槽。满额块的低槽不使用旧序数坐标。 -/
def Low : Prop := ∀ x y : Y.Occ,
  (shapes a s x).high.length = (shapes a s y).high.length → (shapes a s x).high.length < m →
  Diff (a.tails x 1) (a.tails y 1) → pi (a.tails x 1) < pi (a.tails y 1)

theorem strict (low : Low a s pi) {x y : Y.Occ} (h : Diff (a.full x) (a.full y)) :
    index a s pi x < index a s pi y := by
  let l := shapes a s x
  let r := shapes a s y
  obtain ⟨i,same,lt⟩ := h
  rcases (r.bound i).eq_or_lt with eq|sm
  · exact l.next r (l.high_lt r same lt eq)
  have eq := l.high_eq r same (lt.trans sm) sm
  rcases l.quota.eq_or_lt with full|part
  · have other := eq.symm.trans full
    have n := l.tail_lt r full other same lt sm
    unfold index Shape.code
    rw [dif_neg (not_lt.mpr full.ge),dif_neg (not_lt.mpr other.ge)]
    exact Sum.Lex.inr_lt_inr_iff.mpr n
  refine l.within r eq part (low x y eq part ?_)
  exact Alphabet.pivot R ((a.split x).spec 1) ((a.split y).spec 1) same lt
    ((a.split y).bound i (ne_bot_of_gt lt)).1 sm

theorem Shape.same {B : Type} (p : B) (x y : Shape m b S e u) : x.code p = y.code p := by
  have eq : x.high.length = y.high.length := le_antisymm
    (x.once.length_le_of_subset fun j h => (y.exactHigh _).mpr ((x.exactHigh j).mp h))
    (y.once.length_le_of_subset fun j h => (x.exactHigh _).mpr ((y.exactHigh j).mp h))
  rcases x.quota.eq_or_lt with full|part
  · have other := eq.symm.trans full
    obtain ⟨o,_,left,_⟩ := (x.rest full).choose_spec
    obtain ⟨q,_,right,_⟩ := (y.rest other).choose_spec
    have n : x.endSize full = y.endSize other := Fin.ext (le_antisymm
      (o.length_le_of_subset fun j h => (right _).mpr ((left j).mp h))
      (q.length_le_of_subset fun j h => (left _).mpr ((right j).mp h)))
    rw [code,dif_neg full.ge.not_gt,code,dif_neg other.ge.not_gt,n]
  have t := eq ▸ part
  rw [code,dif_pos part,code,dif_pos t,show (⟨_,part⟩ : Fin m) = ⟨_,t⟩ from Fin.ext eq]

theorem equal {x y : Y.Occ} (h : a.full x = a.full y) : index a s pi x = index a s pi y := by
  unfold index
  rw [a.equal h]
  generalize shapes a s x = l
  generalize shapes a s y = r
  revert l
  rw [h];exact fun l => Shape.same _ l r

theorem compare (low : Low a s pi) (x y : Y.Occ) :
    (index a s pi x < index a s pi y ↔ Diff (a.full x) (a.full y)) ∧
    (index a s pi x = index a s pi y ↔ a.full x = a.full y) := by
  refine ⟨⟨fun h => ?_,strict a s pi low⟩,⟨fun h => ?_,equal a s pi⟩⟩ <;>
    rcases tri R D a.names P x.val.1 y.val.1 (R.S x.val.2) (R.S y.val.2) with l|l|l
  · exact l
  · exact (h.ne (equal a s pi l)).elim
  · exact (h.asymm (strict a s pi low l)).elim
  · exact ((strict a s pi low l).ne h).elim
  · exact l
  exact ((strict a s pi low l).ne h.symm).elim
end
end R5ZHZYCover.Price
