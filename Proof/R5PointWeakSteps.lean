import R5PointWeak

/-! 原生展开的宽度、共尾性与局部核验。 -/
set_option autoImplicit false
namespace R5PointWeak
open OmegaY OmegaY.PTO OmegaY.Expansion OmegaY.Expansion.Dynamics OmegaY.Canonical
open Ordinal
open scoped Ordinal
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

/-- 从末列顶点公开读出根列号，不依赖附加的非计算选择。 -/
def cut (xs : List ℕ) : Option ℕ := do
  let m ← (build xs).toOption
  let c ← m[xs.length-1]?
  let a ← c.back?
  let b ← a.left
  return b.column

theorem cut_eq {u : List ℕ} {t : ℕ} (p : Preparation u t) :
    cut (u ++ [t]) = some p.root.column := by
  unfold cut
  rw [p.initial_build]
  simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel]
  change (p.initial[u.length]?.bind fun c => c.back?.bind fun a => a.left.bind fun b => some b.column) = _
  cases h : p.initial[u.length]? with
  | none => have q := p.initial_top; rw [h] at q; contradiction
  | some c =>
    have q := p.initial_top
    rw [h] at q
    change c.back? = some p.lastTop at q
    change (c.back?.bind fun a => a.left.bind fun b => some b.column) = _
    rw [q];simp [p.top_left]

/-- 末位大于 1 的标准词的全部孩子严格递增且共尾。 -/
theorem children {s : GeneratedExpr} {u : List ℕ} {t : ℕ}
    (e : s.val.val = (1::u) ++ [t]) (p : 1 < t) :
    StrictMono (fun n => rho (child s n)) ∧ (⨆ n, rho (child s n)) = rho s := by
  have legal := s.val.property
  rw [e] at legal
  obtain ⟨_,eq,good⟩ := legal.resolve_left (by simp)
  obtain rfl := (List.cons.inj eq).2
  obtain ⟨a⟩ := preparation_total u _ (fun i hi => good i (by simp [hi])) p
  have len (n : ℕ) : (child s n).val.val.length =
      (1::u).length + n * ((1::u).length - a.root.column) := by
    cases n with
    | zero =>
      change (Dynamics.next s.val 0).val.length = _
      rw [next_zero,e];simp
    | succ n =>
      have r := next_run s.val (n+1)
      rw [e] at r
      exact a.expand_length p (Nat.succ_pos n) r
  have mono : StrictMono (fun n => rho (child s n)) := by
    intro i j lt
    apply (rho_lt_iff _ _).mpr
    apply (earlier_branch s.val lt.le).eq_or_desc.resolve_left
    intro he
    have bad := congrArg (fun v : Expr => v.val.length) he
    change (child s i).val.val.length = (child s j).val.val.length at bad
    rw [len,len] at bad
    exact (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right lt (Nat.sub_pos_of_lt a.root_before_last)))
      (Nat.add_left_cancel bad)
  have ne : s.val.val ≠ [] := by simp [e]
  refine ⟨mono,le_antisymm (Ordinal.iSup_le fun n => (child_lt _ ne n).le) ?_⟩
  apply (first_cofinal s ne).2
  rintro _ ⟨n,rfl⟩
  exact (Order.succ_le_iff.mpr (mono (Nat.lt_succ_self n))).trans (Ordinal.le_iSup _ _)

theorem a4_lub : (⨆ n, rho (child a4 n)) = rho a4 :=
  (children (u:=[4,2,6]) (t:=4) a4_values (by decide)).2

theorem x4_lub (t : ℕ) (ht : 5 ≤ t ∧ t ≤ 10) : (⨆ n, rho (child (x4 t ht) n)) = rho (x4 t ht) :=
  (children (u:=[4,2,6,4]) (t:=t) (x4_values t ht) (by omega)).2

theorem a4_two : expand (A 4) 2 = .ok (blocks 4 2) := by cbv

theorem a4_one : expand (A 4) 1 = .ok (blocks 4 1) := by cbv

theorem x4_five : expand (X 4 5) 2 = .ok (A 4 ++ [4,4]) := by cbv
theorem x4_six : expand (X 4 6) 2 = .ok (A 4 ++ [5,9,7,8,12,10]) := by cbv
theorem x4_seven : expand (X 4 7) 2 = .ok (A 4 ++ [6,8]) := by cbv
theorem x4_eight : expand (X 4 8) 2 = .ok (A 4 ++ [7,11]) := by cbv
theorem x4_nine : expand (X 4 9) 2 = .ok (A 4 ++ [8,16]) := by cbv


theorem child_width {s : GeneratedExpr} {u : List ℕ} {t a : ℕ}
    (e : s.val.val = (1::u) ++ [t]) (p : 1 < t) (h : cut ((1::u) ++ [t]) = some a)
    (n : ℕ) : (child s n).val.val.length =
      (1::u).length + n * ((1::u).length - a) := by
  have legal := s.val.property
  rw [e] at legal
  obtain ⟨_,eq,good⟩ := legal.resolve_left (by simp)
  obtain rfl := (List.cons.inj eq).2
  obtain ⟨q⟩ := preparation_total u _ (fun i hi => good i (by simp [hi])) p
  rw [cut_eq q] at h
  obtain rfl := Option.some.inj h
  cases n with
  | zero =>
    change (Dynamics.next s.val 0).val.length = _
    rw [next_zero,e];simp
  | succ n =>
    have r := next_run s.val (n+1)
    rw [e] at r
    exact q.expand_length p (Nat.succ_pos n) r

theorem a4_width (n : ℕ) : (child a4 n).val.val.length = 4+n*2 :=
  child_width (s:=a4) (u:=[4,2,6]) (t:=4) (a:=2) a4_values (by decide) (by cbv) n

private theorem cut5 : cut (X 4 5) = some 4 := by cbv
private theorem cut6 : cut (X 4 6) = some 2 := by cbv
private theorem cut7 : cut (X 4 7) = some 4 := by cbv
private theorem cut8 : cut (X 4 8) = some 4 := by cbv
private theorem cut9 : cut (X 4 9) = some 4 := by cbv
private theorem cut10 : cut (X 4 10) = some 4 := by cbv

theorem x4_cut (t : ℕ) (ht : 5 ≤ t ∧ t ≤ 10) : cut (X 4 t) = some (if t = 6 then 2 else 4) := by
  have h : t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cut5
  · exact cut6
  · exact cut7
  · exact cut8
  · exact cut9
  · exact cut10


theorem x4_width (t : ℕ) (ht : 5 ≤ t ∧ t ≤ 10) (n : ℕ) :
    (child (x4 t ht) n).val.val.length = 5+n*(if t = 6 then 3 else 1) := by
  rw [child_width (s:=x4 t ht) (u:=[4,2,6,4]) (t:=t) (x4_values t ht) (by omega) (x4_cut t ht)]
  split <;> rfl

theorem x4_first (t : ℕ) (ht : 5 ≤ t ∧ t ≤ 10) (ne : t ≠ 6) :
    (child (x4 t ht) 1).val.val = X 4 (t-1) := by
  obtain ⟨p⟩ := preparation_total [4,2,6,4] t (by simp) (by omega)
  have r := next_run (x4 t ht).val 1
  rw [x4_values] at r
  have pr : X 4 (t-1) <+: (child (x4 t ht) 1).val.val :=
    p.decremented_prefix_of_expand (by omega) (by decide) r
  exact (pr.eq_of_length (by rw [x4_width,if_neg ne];rfl)).symm

theorem x4_prev (t : ℕ) (ht : 7 ≤ t ∧ t ≤ 10) :
    child (x4 t (by omega)) 1 = x4 (t-1) (by omega) := by
  apply Subtype.ext; apply Subtype.ext
  rw [x4_first _ _ (by omega),x4_values]
end R5PointWeak
