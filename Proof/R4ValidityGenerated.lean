import R4ValidityFS

/-! Every standard forest and every generated raw expression correspond.
`Raw.Step` suppresses the empty self-loop, so the matching path may stutter there. -/
set_option autoImplicit false
namespace R4Validity
open BTBMS BTBMS.Scan BTBMS.Closure TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open Relation

theorem generated_of_std {e : Forest} (he : IsStd e) : Generated (enc e) := by
  induction he with
  | seed m => rw [enc_seed]; exact ⟨m,.refl⟩
  | @expand e f n h hx ih =>
    by_cases h0 : e = Tree.empty
    · subst e
      rw [expand_empty] at hx
      cases hx
      exact ih
    obtain ⟨m,hm⟩ := ih
    refine ⟨m,hm.head ⟨?_,n,?_⟩⟩
    · exact fun h => h0 (enc_injective (h.trans enc_empty.symm))
    · rw [fs_eq (std_inL h), hx, Option.map_some]

theorem path_of_std {x : Expr} {e : Forest} (he : IsStd e)
    (path : ReflTransGen Raw.Step x (enc e)) : ∃ f, IsStd f ∧ enc f = x := by
  induction path using ReflTransGen.head_induction_on with
  | refl => exact ⟨e,he,rfl⟩
  | head h _ ih =>
    obtain ⟨f,hf,rfl⟩ := ih
    obtain ⟨_,n,hs⟩ := h
    rw [fs_eq (std_inL hf)] at hs
    obtain ⟨a,ha,hax⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨a, .expand n hf ha, hax⟩

theorem generated_iff (x : Expr) : Generated x ↔ ∃ e, IsStd e ∧ enc e = x := by
  constructor
  · rintro ⟨m,hm⟩
    rw [← enc_seed] at hm
    exact path_of_std (.seed m) hm
  · rintro ⟨e,he,rfl⟩; exact generated_of_std he

theorem std_iff (e : Forest) : IsStd e ↔ Generated (enc e) := by
  refine ⟨generated_of_std, fun h => ?_⟩
  obtain ⟨a,ha,h⟩ := (generated_iff _).mp h
  exact enc_injective h ▸ ha

theorem admissible (x : Expr) (g : Generated x) : ∃ e, InL e ∧ enc e = x := by
  obtain ⟨e,h,rfl⟩ := (generated_iff _).mp g
  exact ⟨e, std_inL h, rfl⟩

theorem all_indices (x : Expr) (g : Generated x) (n : Nat) : ∃ y, Raw.fs x n = some y := by
  obtain ⟨e,h,rfl⟩ := admissible x g
  rw [fs_eq h]
  apply Option.isSome_iff_exists.mp
  rw [Option.isSome_map]
  exact Option.isSome_iff_ne_none.mpr (inL_expand_ne_none h n)

/-- Direct input for `R4Prefix.OneExists`, without any cardinal assumption. -/
theorem oneExists : ∀ x : Expr, Generated x → x ≠ .nil → ∃ y, Raw.fs x 1 = some y :=
  fun x g _ => all_indices x g 1

theorem fs_lt {x y : Expr} (g : Generated x) (ne : x ≠ .nil) {n : Nat}
    (h : Raw.fs x n = some y) : ExprLt y x := by
  obtain ⟨e,he,rfl⟩ := admissible x g
  rw [fs_eq he] at h
  obtain ⟨f,hf,rfl⟩ := Option.map_eq_some_iff.mp h
  exact (lt_iff _ _).mpr (expand_lt (fun eq => ne (eq ▸ enc_empty)) he.1 he.2.1 hf)

/-- A smaller generated word can come from any seed. -/
theorem cofinal_raw {x y : Expr} (gx : Generated x) (gy : Generated y) (lt : ExprLt x y) :
    ∃ n z, Raw.fs y n = some z ∧ (ExprLt x z ∨ x = z) ∧ ExprLt z y := by
  obtain ⟨e,he,rfl⟩ := (generated_iff _).mp gx
  obtain ⟨f,hf,rfl⟩ := admissible _ gy
  obtain ⟨n,z,h,l,u⟩ := Closure.cofinal he hf ((lt_iff _ _).mp lt)
  refine ⟨n,enc z,?_,?_,(lt_iff _ _).mpr u⟩
  · rw [fs_eq hf, h, Option.map_some]
  · exact l.lt_or_eq.imp (lt_iff _ _).mpr (congrArg enc)

#print axioms generated_iff
#print axioms std_iff
#print axioms admissible
#print axioms all_indices
#print axioms oneExists
#print axioms fs_lt
#print axioms cofinal_raw
end R4Validity
