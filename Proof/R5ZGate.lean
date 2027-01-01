import R5ZAmount
/-! (10.3a) 的单槽判据。在固定的前额上，触发集合为空或等于闭区间。 -/
set_option autoImplicit false
namespace R5Z.Guard
open BTBMS.Scan R5Z.OY
variable {α : Type} [LinearOrder α] {a b x : α} {P D : List α}

theorem singleton_le : [a] ≤ [b] ↔ a ≤ b := by
  rw [consLe]; simp [le_iff_lt_or_eq]

theorem same_first {p q : α} {U V W : List α} (l : p :: U ≤ q :: V) (h : q :: V ≤ p :: W) :
    p = q ∧ U ≤ V ∧ V ≤ W := by
  rw [consLe] at l h
  rcases l with e|⟨rfl,u⟩
  · exact (h.elim (fun j => e.not_gt j) (fun j => e.ne j.1.symm)).elim
  simpa using And.intro u h

theorem no_singleton {p : α} (l : p :: (P ++ [a]) ≤ [x]) (h : [x] ≤ p :: (P ++ [b])) : False := by
  have e := (same_first l h).2.1
  cases P <;> exact (List.nil_lt_cons _ _).not_ge e

structure Window (D P : List α) (a b : α) : Prop where
  below : D < P ++ [a]
  left : credit D [a] = P ++ [a]
  right : credit D [b] = P ++ [b]

/-- 前额可以是任意跨父归约。只需上端为非增词。 -/
theorem opens (s : Desc (P ++ [b])) (d : D < P ++ [a])
    (l : P ++ [a] ≤ credit D [x]) (h : credit D [x] ≤ P ++ [b]) :
    Window D P a b ∧ a ≤ x ∧ x ≤ b := by
  induction P generalizing D with
  | nil =>
    cases D with
    | nil => exact ⟨⟨d,rfl,rfl⟩,singleton_le.mp l,singleton_le.mp h⟩
    | cons q D =>
      have qa : q < a := by
        simp only [List.nil_append,List.cons_lt_cons_iff] at d
        exact d.resolve_right (fun z => List.not_lt_nil _ z.2)
      rw [credit] at l h
      split at l
      · next qx =>
        rw [if_pos qx] at h
        have ax := singleton_le.mp l
        have xb := singleton_le.mp h
        exact ⟨⟨d,by rw [credit,if_pos qa];rfl,by rw [credit,if_pos (qx.trans_le xb)];rfl⟩,ax,xb⟩
      exact (qa.not_ge ((consLe.mp l).elim (fun e => e.le) (fun e => e.1.le))).elim
  | cons p P ih =>
    simp only [List.cons_append] at s d l h
    cases D with
    | nil => exact (no_singleton (x:=x) l h).elim
    | cons q D =>
      rw [credit] at l h
      split at l
      · next qx => rw [if_pos qx] at h; exact (no_singleton l h).elim
      next qx =>
        rw [if_neg qx] at h
        obtain ⟨rfl,lo,hi⟩ := same_first l h
        have de : D < P ++ [a] := by simpa [List.cons_lt_cons_iff] using d
        obtain ⟨w,ax,xb⟩ := ih s.tail de lo hi
        have pa : ¬ p < a := (ax.trans (le_of_not_gt qx)).not_gt
        have pb : ¬ p < b := (s.le (by simp : b ∈ P ++ [b])).not_gt
        exact ⟨⟨d,by rw [credit,if_neg pa,w.left];rfl,by rw [credit,if_neg pb,w.right];rfl⟩,ax,xb⟩

theorem triggered (s : Desc (P ++ [b])) :
    (D < P ++ [a] ∧ P ++ [a] ≤ credit D [x] ∧ credit D [x] ≤ P ++ [b]) ↔
      Window D P a b ∧ a ≤ x ∧ x ≤ b := by
  refine ⟨fun w => opens s w.1 w.2.1 w.2.2,?_⟩
  rintro ⟨w,ax,xb⟩
  exact ⟨w.below,w.left.symm.trans_le ((credit_strict D).monotone (singleton_le.mpr ax)),
    ((credit_strict D).monotone (singleton_le.mpr xb)).trans_eq w.right⟩

theorem slot (c : BT.Row α) (i : ℕ) (s : Noninc (P ++ [b])) :
    (BT.amount c < P ++ [a] ∧ P ++ [a] ≤ BT.amount (c ++ [(i,x)]) ∧
       BT.amount (c ++ [(i,x)]) ≤ P ++ [b]) ↔
      Window (BT.amount c) P a b ∧ a ≤ x ∧ x ≤ b := by
  rw [amount_append]; exact triggered s

end R5Z.Guard
