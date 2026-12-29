import R5PointAnchorFinal
/-! 标准式内层无空列，统一移植精确等于只在最外层换空列。 -/
set_option autoImplicit false
namespace R5PointAnchor
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw TBMSY.BTBMS.NER.Raw.Scope
open R5WReselectReview
open R5TriProbe (R)
namespace Move
variable (u : Move)

theorem cells_map (c : Column) (g : ∀ e ∈ c.entries, 0 < e.1 ∧ u.word e.2 = raise 1 u.d e.2) :
    u.cells c = raiseColumn 1 u.d c := by
  apply column_eq
  rw [ents,raised_entries]
  refine List.map_congr_left fun x h => ?_
  simp [cell,raised,(g x h).2,bump,(g x h).1.ne']

theorem inside {x : Expr} {A : Stack} {k i : ℕ} (h : OK A k i x) (l : 0 < k) :
    u.word x = raise 1 u.d x := by
  induction h with
  | nil => rfl
  | @snoc A k i b c _ host cells _ ih sub =>
    have ne : c ≠ .nil := by intro e; subst c; exact (not_le.mpr l) host
    have eq : u.column c = u.cells c := by cases c <;> first | contradiction | rfl
    rw [word,raise,ih l,eq,u.cells_map c (fun e m => ⟨(cells e m).1,sub e m (Nat.succ_pos _)⟩)]

noncomputable def outer (c : Column) := if c = .nil then u.z else raiseColumn 1 u.d c

theorem outside {x : Expr} {A : Stack} {k i : ℕ} (h : OK A k i x) :
    (u.word x).columns = x.columns.map u.outer := by
  induction h with
  | nil => rfl
  | @snoc A k i b c left _ cells branches ih _ =>
    have eq : u.column c = u.outer c := by
      unfold outer
      split
      · subst c; rfl
      · rw [← u.cells_map c (fun e m => ⟨(cells e m).1,u.inside (branches e m) (Nat.succ_pos _)⟩)]
        cases c <;> first | contradiction | rfl
    rw [word,Expr.columns,Expr.columns,eq,List.map_append,ih]; rfl

theorem transplant (b : Expr) (x : Cut) :
    (join b u (code x)).columns = b.columns ++ (code x).columns.map u.outer := by
  rw [join,Expr.columns_append,outside _ (generated_ok (gen x))]

theorem lift_step {x : Cut} {b : Expr} (l : b.columns.length = u.d) (ne : code x ≠ .nil) (g : Generated (join b u (code x))) (n : ℕ) :
    R4Prefix.Path (join b u (code (child x n))) (join b u (code x)) := by
  have liveStep (h : Live (code x)) : Raw.fs (join b u (code x)) n =
      some (join b u (code (child x n))) :=
    u.transport (spine_std x.val.property (live_std h).1 (live_std h).2) h.ne l (fs x n)
  rcases split_word (code x) with nil|⟨a,last⟩|live
  · contradiction
  · apply R4Prefix.columns
    · exact g
    · rw [drop _ last,last,join,join,word,Expr.append_snoc,Expr.columns]
      exact List.prefix_append _ _
  · refine .single ⟨?_,n,liveStep live⟩
    obtain ⟨_,_,_,_,e⟩ := live
    simp [e,join,word]

theorem lift_le {x z : Cut} {b : Expr} (l : b.columns.length = u.d) (le : R x ≤ R z)
    (g : Generated (join b u (code z))) : R4Prefix.Path (join b u (code x)) (join b u (code z)) := by
  induction z using R5WEqualityWindow.orderF.wf.induction with
  | h z ih =>
    rcases le.eq_or_lt with eq|lt
    · have same : x = z := by
        exact R5WEqualityWindow.orderF.trichotomous x z
          (fun h => eq.not_lt ((R5TriProbe.compare x z).mpr h))
          (fun h => eq.not_gt ((R5TriProbe.compare z x).mpr h))
      subst z; exact .refl
    · have ne : code z ≠ .nil := fun e => by rw [rank_nil e] at lt; exact (not_lt_of_ge bot_le) lt
      obtain ⟨n,a⟩ := cofinal lt
      have p := u.lift_step l ne g n
      exact (ih _ (prior ne n) a (R4Prefix.generated g p)).trans p
end Move

/-- J 以下所有实际标准式的移植仍在 J 以下。 -/
theorem below_jump (x : Cut) (l : R x < R J) :
    ∃ y : Cut, R y < R J ∧ code y = join (code L) attach (code x) ∧
      R y = R L * Ordinal.omega0 ^ R x := by
  obtain ⟨n,e⟩ := cofinal l
  have m : (code L).columns.length = attach.d := by rw [code_L]; rfl
  have p := attach.lift_le m e (by rw [show child J n = term n by rfl,← term_succ]; exact gen _)
  rw [show child J n = term n by rfl,← term_succ] at p
  obtain ⟨y,eq,t⟩ := of_path p
  refine ⟨y,t.trans_lt (smaller (x := J) (by rw [code_J]; simp) _),eq,?_⟩
  exact rank_power (cs := [high]) (by rw [code_L]; rfl) m rfl eq
end R5PointAnchor
