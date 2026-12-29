import R5TriFrameBase

namespace R5TriFrame
open OmegaY YNext YNext.TreeBook IBLP IBLP.WF030 IBLP.Shift
open scoped Classical
noncomputable section
variable {K x y z d n i j m : ℕ} {F : Frame} {X : Diagram} {M : Marks} {s t : Row}

theorem prev_bump (a : Adj F y s d) : prev F y (Row.bump s d) = s := by
  let S := (F.leaves y).filter (· < Row.bump s d)
  have f : s ∈ S := Finset.mem_filter.mpr ⟨a.leaf,Row.lt_bump _ _⟩
  have e : S.Nonempty := ⟨_,f⟩
  unfold prev
  dsimp only
  rw [dif_pos e]
  have h := Finset.mem_filter.mp (S.max'_mem e)
  exact le_antisymm (a.toTail.maximal h.1 h.2) (S.le_max' _ f)

theorem prev_split (F : Frame) (y : ℕ) (t : Row) :
    prev F y t = 0 ∨ (In F y (prev F y t) ∧ prev F y t < t) := by
  unfold prev
  dsimp only
  split
  · exact .inr (Finset.mem_filter.mp (Finset.max'_mem _ _))
  exact .inl rfl

theorem prev_ge (a : In F y s) (b : s < t) : s ≤ prev F y t := by
  let S := (F.leaves y).filter (· < t)
  have f : s ∈ S := Finset.mem_filter.mpr ⟨a,b⟩
  have e : S.Nonempty := ⟨_,f⟩
  unfold prev
  dsimp only
  rw [dif_pos e]
  exact S.le_max' _ f

namespace Layout
variable (h : Layout K F X M)
include h

theorem pair (w : y < F.width) (e : Site F y s) : PairAt F X M y s := by
  rcases e with e|rfl
  · exact (h.leaf w e).pair
  exact (h.boundary w).pair

theorem toSite {t : Row} (w : y < F.width) (e : Site F y t)
    (a : s = 0 ∨ In F y s) (l : s < t) :
    M.B y s < M.A y t ∧ Under X (M.B y s) (M.A y t) := by
  have p := h.pair w e
  have q : s ≤ prev F y t := by
    rcases a with rfl|a
    · rcases prev_split F y t with u|u
      · exact u.ge
      exact Row.zero_lt_one.le.trans (h.frame.positive w u.1)
    exact prev_ge a l
  rcases q.eq_or_lt with rfl|q
  · exact ⟨p.first.lt,.one p.first⟩
  rcases prev_split F y t with u|u
  · have : (0 : Row) ≤ s := a.elim Eq.ge (fun b => Row.zero_lt_one.le.trans (h.frame.positive w b))
    exact (q.not_ge (u.le.trans this)).elim
  have g := (h.leaf w u.1).pair.second
  have f := toSite w (.inl u.1) a q
  exact ⟨f.1.trans (g.lt.trans p.first.lt), (f.2.step g).step p.first⟩
termination_by M.A y t
decreasing_by exact g.lt.trans p.first.lt

theorem below (w : y < F.width) (a : s = 0 ∨ In F y s) :
    M.B y s < M.B y F.limit ∧ Under X (M.B y s) (M.B y F.limit) := by
  have l : s < F.limit := by
    rcases a with rfl|a
    · exact Row.zero_lt_one.trans (h.frame.bounded w (h.frame.first w))
    exact h.frame.bounded w a
  have f := h.toSite w (.inr rfl) a l
  have g := (h.boundary w).pair.second
  exact ⟨f.1.trans g.lt, f.2.step g⟩

theorem earlier (l : x < y) (w : y < F.width) : M.B x F.limit < M.B y 0 := by
  have a := h.star (show x+1 < F.width by omega)
  exact a.first.lt.trans (a.second.lt.trans (h.gap l w).1)

theorem head (w : y < F.width) (a : Site F y s) : M.B y 0 < M.A y s := by
  apply (h.toSite w a (.inl rfl) _).1
  rcases a with a|rfl
  · exact Row.zero_lt_one.trans_le (h.frame.positive w a)
  exact Row.zero_lt_one.trans (h.frame.bounded w (h.frame.first w))

end Layout

namespace Tails
variable {v : ℕ → ℕ} (h : Tails F X M m v)
include h

theorem along (l : i ≤ j) (u : j ≤ m) : Under X (v i) (v j) := by
  induction l with
  | refl => exact .refl
  | step _ ih => exact (ih (by omega)).trans (h.step _ (by omega)).2

theorem terminal : M.B (F.width-1) F.limit < X.length ∧
    Under X (M.B (F.width-1) F.limit) X.length := by
  rw [←h.base,←h.last]
  exact ⟨(h.step 0 h.pos).1.trans_le (h.along h.pos le_rfl).le,h.along (Nat.zero_le _) le_rfl⟩
end Tails

end
end R5TriFrame
