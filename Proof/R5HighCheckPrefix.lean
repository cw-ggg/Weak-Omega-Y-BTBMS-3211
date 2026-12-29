import R5HighCheckPath

/-! 全前缀归约保留每个顶位。给定严格递增的顶位列，可直接比较其长度。 -/
set_option autoImplicit false
namespace R5HighCheck
open BTBMS BTBMS.Scan R5WColors

theorem normalize (D : Key) (w : List Key) (h : ∀ x ∈ w, x ≤ D) :
    (nu w).count D = w.count D := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    by_cases hi : ∀ z ∈ xs, z ≤ x
    · rw [nu_cons_of_le hi,List.count_cons,List.count_cons,ih h.2]
    · push Not at hi
      obtain ⟨z,hz,l⟩ := hi
      rw [nu_cons_of_lt ⟨z,hz,l⟩,ih h.2,List.count_cons]
      simp [(l.trans_le (h.2 _ hz)).ne]

theorem Row.normal {k m b : ℕ} {c : Column} (h : Row k m b c) (i : ℕ) :
    (nu ((keys b c).take i)).count (cap k) = tops k b (c.take i) ∧ tops k b (c.take i) ≤ m := by
  have l := List.take_sublist i (keys b c)
  rw [normalize _ _ (fun _ hx => h.le_keys _ (l.subset hx))]
  simp only [tops,keys,List.map_take]
  exact ⟨trivial,(l.count_le _).trans h.2⟩

theorem positions {D : Key} {w : List Key} {n : ℕ} (f : Fin n → ℕ) (inc : StrictMono f)
    (hf : ∀ a, w[f a]? = some D) : n ≤ w.count D := by
  induction n generalizing w with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨last,e⟩ := List.getElem?_eq_some_iff.mp (hf (Fin.last n))
    have bound : n ≤ (w.take (f (Fin.last n))).count D := by
      refine ih (fun a => f a.castSucc) (fun a b l => inc (Fin.castSucc_lt_castSucc_iff.mpr l)) ?_
      intro a
      rw [List.getElem?_take,if_pos (inc (Fin.castSucc_lt_last a)),hf]
    have eq := congrArg (List.count D) (List.take_append_drop (f (Fin.last n)) w)
    rw [List.drop_eq_getElem_cons last,e,List.count_append,List.count_cons,beq_self_eq_true,if_pos rfl] at eq
    omega

theorem Row.no_extra {k m b : ℕ} {c : Column} (h : Row k m b c) (f : Fin (m+1) → ℕ)
    (inc : StrictMono f) (hf : ∀ a, (keys b c)[f a]? = some (cap k)) : False :=
  (Nat.not_succ_le_self _) ((positions f inc hf).trans h.2)

end R5HighCheck
