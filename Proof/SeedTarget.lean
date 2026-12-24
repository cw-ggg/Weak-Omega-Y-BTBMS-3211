import CoverWindow

/-! The concrete two-column seed of PROOF.md §6. -/
set_option autoImplicit false
namespace WeakE.Cover
open OmegaY TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second

def seedRow (w : List Letter) : Column :=
  w.foldl (fun c a => c.snoc 1 (height 1 a)) .nil

/-- One physical head per coordinate of `cap D`, all pointing to column zero. -/
def A_D (D : Nat) : Expr := one.snoc (seedRow (code (cap D)))

variable {D : Nat}

private theorem seedRow_snoc (w : List Letter) (a : Letter) :
    seedRow (w ++ [a]) = (seedRow w).snoc 1 (height 1 a) := by
  simp [seedRow]

theorem seedRow_entries (w : List Letter) :
    (seedRow w).entries = w.map (fun a => (1, height 1 a)) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih => rw [seedRow_snoc, Column.entries, ih, List.map_append]; rfl

theorem A_D_width (D : Nat) : (A_D D).columns.length = 2 := rfl

theorem A_D_heads (D : Nat) : (seedRow (code (cap D))).entries.length = D + 1 := by
  simp [seedRow_entries, code]

private theorem seedRow_reads (w : List Letter) (ok : ∀ a ∈ w, Valid 1 a) :
    Reads 1 (seedRow w) w := by
  induction w using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton w a ih =>
    rw [seedRow_snoc]
    exact .add (p := 0) (ih fun b hb => ok b (by simp [hb])) (by decide) (fun _ => rfl)
      (ok a (by simp))

theorem A_D_reads (D : Nat) : Reads 1 (seedRow (code (cap D))) (code (cap D)) := by
  apply seedRow_reads
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  change cap D i = ⊤ ∨ cap D i < (↑(1 : Nat) : WithTop Nat)
  by_cases h : i = 0
  · right
    simp [cap, h]
  · left; simp [cap, h]

private theorem seed_first (D : Nat) :
    ∃ t, (seedRow (code (cap D))).entries =
      (1, (Expr.ofColumns (List.replicate D (two 2 2))).snoc (two 2 1)) :: t := by
  rw [seedRow_entries, code, List.ofFn_succ, List.map_cons, height_pos]
  exact ⟨_, rfl⟩

theorem A_D_lt_Fn (D : Nat) : ExprLt (A_D D) (Fn D) := by
  have h : ExprLt ((Expr.ofColumns (List.replicate D (two 2 2))).snoc (two 2 1)) (Fheight D) := by
    unfold Fheight Expr.ofColumns
    rw [List.replicate_succ', List.foldl_append]
    exact lt_after_prefix _ [] (a := two 2 1) (b := two 2 2) (by decide +kernel)
  obtain ⟨t, e⟩ := seed_first D
  apply lt_after_prefix one []
  rw [columnCmp, column_comparators, e, List.map_cons]
  change (match TBMS.Native.cmp _ (Fheight D) with | .eq => _ | d => d) = .lt
  unfold ExprLt at h
  rw [h]

theorem Fn_pred_lt_A_D (hD : 0 < D) : ExprLt (Fn (D - 1)) (A_D D) := by
  have h : ExprLt (Fheight (D - 1))
      ((Expr.ofColumns (List.replicate D (two 2 2))).snoc (two 2 1)) := by
    unfold Fheight
    rw [Nat.sub_add_cancel hD]
    exact prefix_lt_snoc _ _
  obtain ⟨t, e⟩ := seed_first D
  apply lt_after_prefix one []
  rw [columnCmp, e]
  change (match TBMS.Native.cmp (Fheight (D - 1)) _ with | .eq => _ | d => d) = .lt
  unfold ExprLt at h
  rw [h]

/-- The segment carrier requires generation in addition to the raw upper bound. -/
def seedTarget (g : Generated (A_D D)) : Segment :=
  ⟨A_D D, g, .inl (_root_.trans (A_D_lt_Fn D)
    (_root_.trans (Fn_lt_F D) (_root_.trans F_lt_En0 (En_lt_E 0))))⟩

theorem seed_shape (g : Generated (A_D D)) : Shape (seedTarget g) := by
  intro i c eq
  change ([.nil, seedRow (code (cap D))] : List Column)[i]? = some c at eq
  match i with
  | 0 =>
    have e : Column.nil = c := Option.some.inj eq
    subst c
    exact ⟨⟨[], .nil⟩, by omega⟩
  | 1 =>
    have e : seedRow (code (cap D)) = c := Option.some.inj eq
    subst c
    refine ⟨⟨_, A_D_reads D⟩, fun _ hn => ?_⟩
    have n := A_D_heads D
    rw [hn, Column.entries, List.length_nil] at n
    omega
  | _ + 2 => simp at eq

private theorem last_head {x : Segment} {w : List Letter} {c : Column}
    (eq : x.val.columns[1]? = some c) (read : Reads 1 c w) (ne : w ≠ [])
    (desc : WordPrice.Desc w) : Head x 1 0 w := by
  cases read with
  | nil => exact (ne rfl).elim
  | @add shell s p a prev hp _ ok =>
    have e : p = 0 := by omega
    subst p
    exact ⟨by decide, _, shell, s, a, eq, prev, ok, List.prefix_refl _,
      (WordPrice.ν_of_desc desc).symm.le⟩

theorem seed_hop (g : Generated (A_D D)) : Hop (seedTarget g) 1 0 (cap D) := by
  exact last_head rfl (A_D_reads D) (by simp [code, List.ofFn_succ]) (code_desc _)

theorem seed_covers (g : Generated (A_D D)) :
    Covers D (Expansion.Dynamics.diagram (PTO.root D).val) (seedTarget g) := by
  refine ⟨seed_shape g, (A_D_width D).trans (seed_size D).symm, ?_⟩
  intro _ e
  obtain ⟨hc, hp, b⟩ := seed_edge D e
  rw [hc, hp]
  exact .one ((seed_hop g).weaken b)

theorem seed_below (g : Generated (A_D D)) :
    prior (seedTarget g) (layer D) ∧ Label D (PTO.root D) (seedTarget g) :=
  ⟨A_D_lt_Fn D, seed_dimension D, seed_covers g⟩

theorem generated_of_path (p : Relation.ReflTransGen Raw.Step (A_D D) (Fn D)) :
    Generated (A_D D) := by
  obtain ⟨n, h⟩ := generatedFn D
  exact ⟨n, p.trans h⟩

#print axioms A_D
#print axioms seedRow_entries
#print axioms A_D_width
#print axioms A_D_heads
#print axioms A_D_reads
#print axioms A_D_lt_Fn
#print axioms Fn_pred_lt_A_D
#print axioms seedTarget
#print axioms seed_shape
#print axioms seed_hop
#print axioms seed_covers
#print axioms seed_below
#print axioms generated_of_path
end WeakE.Cover
