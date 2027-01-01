import R5ZPhysBTEqual

/-! 真实首遇的同层 C。仅要求右边每个公用位置的下一列达到单步下界。 -/
set_option autoImplicit false
namespace R5Z.PhysBT
open BTBMS Scan Closure R5Z.BT

abbrev forest (A : Stack) : Forest := Tree.node A

theorem head_lt {c a : Column} (h : forest [c] < forest [a]) (X Y : Stack) :
    forest (c::X) < forest (a::Y) := by
  change Tree.cmpCols compare [c] [a] = .lt at h
  change Tree.cmpCols compare (c::X) (a::Y) = .lt
  rw [Tree.cmpCols,Tree.cmpCols] at h
  rw [Tree.cmpCols]
  cases e : Tree.cmpCol compare c a <;> simp_all only [Ordering.then,reduceCtorEq]

theorem cons_le (c : Column) (X Y : Stack) :
    forest (c::X) ≤ forest (c::Y) ↔ forest X ≤ forest Y := by
  rw [← not_lt,← not_lt]
  change (¬ Tree.cmpCols compare (c::Y) (c::X) = .lt) ↔ (¬ Tree.cmpCols compare Y X = .lt)
  rw [Tree.cmpCols,cmpCol_self_D3]; rfl

theorem extend_or_prefix {J R : Stack} (h : forest J ≤ forest R) :
    J <+: R ∨ ∀ Y : Stack, forest (J ++ Y) < forest R := by
  induction J generalizing R with
  | nil => exact .inl List.nil_prefix
  | cons c J ih =>
    cases R with
    | nil => exact absurd (show forest [] < forest (c::J) from rfl) h.not_gt
    | cons a R =>
      rcases lt_trichotomy (forest [c]) (forest [a]) with u | u | u
      · exact .inr fun Y => head_lt u _ _
      · have eq : c = a := by simpa [forest] using u
        subst a
        rcases ih ((cons_le _ _ _).mp h) with v | v
        · obtain ⟨X,rfl⟩ := v; exact .inl ⟨X,rfl⟩
        · exact .inr fun Y => lt_of_not_ge (fun e => (v Y).not_ge ((cons_le _ _ _).mp e))
      · exact absurd (head_lt u _ _) h.not_gt

/-- 水平段起始号 b。只在该段真的有公用标记时检查强制回复与公用性传递。 -/
structure Closed (b : ℕ) (pub : ℕ → Prop) (R : Stack) : Prop where
  reply : ∀ (P : Stack) c X a, R = P ++ c::X → pub (b+P.length) →
    nextMin (b+P.length) c = some a → ∃ r Y, X = r::Y ∧ forest [a] ≤ forest [r]
  link : ∀ (P : Stack) c a X, R = P ++ c::a::X → pub (b+P.length) →
    g (row (b+P.length+1) a) two = some (b+P.length) → pub (b+P.length+1)

variable {b : ℕ} {pub : ℕ → Prop} {P R X : Stack} {c : Column}

theorem Closed.fill_le (h : Closed b pub R) (n : ℕ) (cut : R = P ++ c::X)
    (active : pub (b+P.length)) : forest (fill n (b+P.length) c) ≤ forest X := by
  induction n generalizing P c X with
  | zero => exact empty_le_D3 _
  | succ n ih =>
    rw [fill_succ]
    cases e : nextMin (b+P.length) c with
    | none => exact empty_le_D3 _
    | some a =>
      obtain ⟨r,Y,rfl,le⟩ := h.reply _ _ _ _ cut active e
      rcases le.lt_or_eq with lt | eq
      · exact (head_lt lt _ _).le
      · have same : a = r := by simpa [forest] using eq
        subst r
        refine (cons_le _ _ _).mpr ?_
        have next := h.link _ _ _ _ cut active (next_public e)
        have l : b+(P ++ [c]).length = b+P.length+1 := by simp [Nat.add_assoc]
        rw [← l]
        exact ih (P := P ++ [c]) (by simp [cut]) (l.symm ▸ next)

private theorem append_le (A : Stack) {U V : Stack} (l : forest U ≤ forest V) :
    forest (A ++ U) ≤ forest (A ++ V) := by
  induction A with
  | nil => exact l
  | cons a A ih => exact (cons_le _ _ _).mpr ih

/-- 在真实末列 c 上读 mark、办理最低回复，直到该层不再强制。 -/
def complete (b : ℕ) (P : Stack) (c : Column) :=
  forest ((P ++ [c]) ++ closeLevel (b+P.length) c)

theorem le_complete (b : ℕ) (P : Stack) (c : Column) : forest (P ++ [c]) ≤ complete b P c :=
  by simpa [complete] using append_le (P ++ [c]) (U := []) (V := closeLevel (b+P.length) c) (empty_le_D3 _)

theorem Closed.complete_le (h : Closed b pub R) (active : pub (b+P.length)) :
    complete b P c ≤ forest R ↔ forest (P ++ [c]) ≤ forest R := by
  refine ⟨(le_complete _ _ _).trans,fun a => ?_⟩
  rcases extend_or_prefix a with ⟨Y,e⟩ | l
  · have cut : R = P ++ c::Y := by rw [← e,List.append_assoc]; rfl
    have lower := h.fill_le (debt (row (b+P.length) c)) cut active
    rw [← e]
    exact append_le _ lower
  · exact (l _).le

/-- 首遇在水平末列，末路的内部补高无需再改动时，给出原版 π 与 C 合成的判据。 -/
theorem Closed.project_le (h : Closed b pub R) (active : pub (b+P.length)) {w : ℕ} {V : Forest}
    (last : project w V = forest (P ++ [c])) :
    complete b P c ≤ forest R ↔ V ≤ shift w 1 (forest R) := by
  rw [h.complete_le active,← last,BT.project_le]

end R5Z.PhysBT
