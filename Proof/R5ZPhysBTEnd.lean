import R5ZPhysBTInterval

/-! 对应 graded_static.close 的末路递归；公用性由每次装回的实际列确定。 -/
set_option autoImplicit false
namespace R5Z.PhysBT
open BTBMS Scan Closure R5Z.BT

/-- 每层只要求公用列的下一列达到单步下界。内价栈截止于宿主。 -/
inductive Sealed : Stack → Forest → Prop where
  | node {A R : Stack} : Local A R →
      (∀ (P : Stack) c X, R = P ++ c::X → ∀ v ∈ c, Sealed ((A ++ P) ++ [c]) v.2) →
      Sealed A (forest R)

inductive Horizontal (A P : Stack) (c : Column) : Forest → Prop where
  | off : ¬Public ((A ++ P) ++ [c]) (A.length+P.length) → Horizontal A P c (forest (P ++ [c]))
  | on : Public ((A ++ P) ++ [c]) (A.length+P.length) → Horizontal A P c (complete A.length P c)

def Skip (z : ℕ) (H : Forest) : Prop :=
  H = Tree.empty ∨ H.cols.head? = some [(z,Tree.empty)]

inductive Closes : Stack → Forest → Forest → Prop where
  | empty {A : Stack} : Closes A Tree.empty Tree.empty
  | flat {A P : Stack} {l : Column} {p : ℕ} {H G : Forest} :
      Skip (A.length+P.length) H → Horizontal A P (l ++ [(p,H)]) G →
      Closes A (forest (P ++ [l ++ [(p,H)]])) G
  | deep {A P : Stack} {l : Column} {p : ℕ} {H K G : Forest} :
      ¬Skip (A.length+P.length) H →
      Closes ((A ++ P) ++ [l ++ [(p,H)]]) H K → Horizontal A P (l ++ [(p,K)]) G →
      Closes A (forest (P ++ [l ++ [(p,H)]])) G

variable {A B P : Stack} {c : Column} {H G R : Forest}

theorem Horizontal.ext (a : Horizontal A P c G) : forest (P ++ [c]) ≤ G := by
  cases a with
  | off => exact le_rfl
  | on => exact le_complete _ _ _

theorem Horizontal.le (a : Horizontal A P c G) (agree : Agree A B) (closed : Sealed B R)
    (le : forest (P ++ [c]) ≤ R) : G ≤ R := by
  cases a with
  | off => exact le
  | on active =>
    cases closed with
    | @node _ X localBound _ =>
      rw [agree.size]
      rcases extend_or_prefix le with ⟨Y,e⟩ | strict
      · have h := (agree.append (P ++ [c])).public_tail (p := A.length+P.length) (by simp)
          (by rw [← List.append_assoc]; exact active) Y
        rw [List.append_assoc,e,agree.size] at h
        exact (localBound.closed.complete_le h).mpr le
      · exact (strict _).le

theorem Closes.ext (a : Closes A H G) : H ≤ G := by
  induction a with
  | empty => exact le_rfl
  | flat _ h => exact h.ext
  | @deep A P l p H K G _ _ h ih =>
    apply le_trans _ h.ext
    apply le_of_not_gt
    intro lt
    obtain ⟨c,_,_,b,d⟩ := level_interval le_rfl lt
    obtain ⟨_,_,_,u,v⟩ := column_interval b d
    exact (ih.trans u).not_gt v

theorem Closes.le (a : Closes A H G) (agree : Agree A B) (closed : Sealed B R)
    (le : H ≤ R) : G ≤ R := by
  induction a generalizing B R with
  | empty => exact le
  | flat _ h => exact h.le agree closed le
  | @deep A P l p H K G notSkip _ h ih =>
    apply h.le agree closed
    apply le_of_not_gt
    intro lt
    cases closed with
    | @node _ X _ inner =>
      obtain ⟨c,Y,e,b,d⟩ := level_interval le lt
      obtain ⟨U,T,rfl,u,v⟩ := column_interval b d
      have active : Tree.empty < H := Forest.empty_lt (fun eq => notSkip (.inl eq))
      have exactStack := (agree.append P).snoc (public_send (A ++ P).length p l T active u)
      have inside := inner _ _ _ e (p,U) (by simp)
      exact v.not_ge (ih exactStack inside u)

/-- 不要求 J 有任何同出口或排序条件。只要各级非空末列可以分出末槽。 -/
inductive Formed : Forest → Prop where
  | node {X : Stack} : (∀ c ∈ X, c ≠ []) →
      (∀ c ∈ X, ∀ v ∈ c, Formed v.2) → Formed (forest X)

theorem horizontal_exists (A P : Stack) (c : Column) : ∃ G, Horizontal A P c G := by
  by_cases active : Public ((A ++ P) ++ [c]) (A.length+P.length)
  · exact ⟨_,.on active⟩
  · exact ⟨_,.off active⟩

theorem Formed.close (f : Formed H) (A : Stack) : ∃ G, Closes A H G := by
  induction f generalizing A with
  | @node X nonempty _ ih =>
    induction X using List.reverseRecOn with
    | nil => exact ⟨_,.empty⟩
    | append_singleton P c _ =>
      have m : c ∈ P ++ [c] := by simp
      have ne := nonempty c m
      induction c using List.reverseRecOn with
      | nil => contradiction
      | append_singleton l a _ =>
        obtain ⟨p,H⟩ := a
        by_cases h : Skip (A.length+P.length) H
        · obtain ⟨_,u⟩ := horizontal_exists A P (l ++ [(p,H)])
          exact ⟨_,.flat h u⟩
        · obtain ⟨K,u⟩ := ih _ m (p,H) (by simp) ((A ++ P) ++ [l ++ [(p,H)]])
          obtain ⟨_,v⟩ := horizontal_exists A P (l ++ [(p,K)])
          exact ⟨_,.deep h u v⟩

theorem Closes.le_iff (a : Closes A H G) (closed : Sealed A R) : G ≤ R ↔ H ≤ R :=
  ⟨a.ext.trans,a.le (.refl A) closed⟩

theorem Closes.project_le {w : ℕ} {V : Forest} (a : Closes A (project w V) G)
    (closed : Sealed A R) : G ≤ R ↔ V ≤ shift w 1 R := by
  rw [a.le_iff closed,BT.project_le]

end R5Z.PhysBT
