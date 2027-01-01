import R5ZRaisedTrace
/-! 一棵原生后体在逐行付款父字中的完整表示。包括早父，尚未收并同父的等价件。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Z.Failure
open OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A B : Table} {x i j q d : ℕ} {X : List ℕ}

noncomputable section
open Classical

def parents (A : Table) (x : ℕ) : List ℕ :=
  Classical.choose (OY.trace_exists (A.fits x) (fun _ => True) x)

theorem parents_spec (A : Table) (x : ℕ) :
    OY.Trace (col A x) x (fun _ => True) (parents A x) :=
  Classical.choose_spec (OY.trace_exists (A.fits x) (fun _ => True) x)

theorem parents_eq (p : OY.Trace (col A x) x (fun _ => True) X) : parents A x = X :=
  (OY.trace_unique (A.fits x)).unique (parents_spec A x) p

theorem parents_le (s : A.Same B x) :
    parents A x ≤ parents B x ↔ Dom (col A x) (col B x) x := by
  have e : ∀ U, OY.screen (fun _ => True) U = U :=
    fun U => column_eq fun _ _ => and_iff_right trivial
  have a := OY.trace_order (s.fits le_rfl (A.fits x)) (B.fits x) (parents_spec A x) (parents_spec B x)
  rw [e,e] at a
  exact a.symm

theorem parents_lt (s : A.Same B x) (h : Earlier (col A x) (col B x) x) :
    parents A x < parents B x :=
  lt_of_not_ge fun u => h.not_ge ((parents_le s.symm).mp u)

/-- 只用原生底树关系选取正文，故不会在 X 处人为终止原表。 -/
def sites (A : Table) (q n : ℕ) : List ℕ :=
  (List.range n).filter fun i => decide (A.BelowCol q i)

def bodyAt (A : Table) (q n : ℕ) := (sites A q n).map (parents A)
def body (A : Table) (q : ℕ) : List (List ℕ) := bodyAt A q A.n

theorem mem_sites : i ∈ sites A q x ↔ i < x ∧ A.BelowCol q i := by
  simp [sites]

theorem sites_prev (l : x ≤ q+1) : sites A q x = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i e
  obtain ⟨a,b⟩ := mem_sites.mp e
  have y := b.left;omega

theorem sites_next (A : Table) (q x : ℕ) : sites A q (x+1) =
    sites A q x ++ (if A.BelowCol q x then [x] else []) := by
  by_cases b : A.BelowCol q x <;> simp [sites,List.range_succ,b]

theorem body_same (s : A.Same B x) (q : ℕ) : bodyAt A q x = bodyAt B q x := by
  have h : sites A q x = sites B q x := by
    apply List.filter_congr
    intro i v
    have l := List.mem_range.mp v
    have z : A.BelowCol q i ↔ B.BelowCol q i := exists_congr fun _ => s l
    simp [z]
  rw [bodyAt,bodyAt,h]
  exact List.map_congr_left fun i e => parents_eq (by
    have b := parents_spec B i
    rw [← s.colEq (mem_sites.mp e).1] at b;exact b)

theorem body_end (b : A.BelowCol q x) (v : A.n = x+1) :
    body A q = bodyAt A q x ++ [parents A x] := by
  rw [body,v,bodyAt,sites_next,if_pos b,List.map_append];rfl

theorem body_part (b : A.BelowCol q x) :
    ∃ R, body A q = bodyAt A q x ++ (parents A x :: R) := by
  obtain ⟨h,e⟩ := b
  obtain ⟨n,y⟩ := Nat.exists_eq_add_of_le (Table.bound e)
  rw [body,y,bodyAt,sites,List.range_add,List.filter_append,List.map_append]
  rw [show List.filter _ (List.range (x+1)) = sites A q (x+1) from rfl,sites_next,
    if_pos (show A.BelowCol q x from ⟨_,e⟩),List.map_append,List.append_assoc]
  exact ⟨_,rfl⟩

theorem body_strict (s : A.Same B x) (a : A.BelowCol q x) (b : B.BelowCol q x)
    (lt : parents A x < parents B x) : body A q < body B q := by
  obtain ⟨R,y⟩ := body_part a
  obtain ⟨T,z⟩ := body_part b
  rw [y,z,body_same s]
  clear y z
  induction bodyAt B q x with
  | nil => exact List.Lex.rel lt
  | cons _ _ ih => exact List.Lex.cons ih

theorem body_weak (s : A.Same B x) (a : A.BelowCol q x) (b : B.BelowCol q x)
    (le : Dom (col A x) (col B x) x) (ending : A.n = x+1) : body A q ≤ body B q := by
  obtain ⟨T,z⟩ := body_part b
  rw [body_end a ending,z,body_same s]
  clear z
  induction bodyAt B q x with
  | nil =>
    rw [List.nil_append,List.nil_append,OY.consLe]
    exact ((parents_le s).mpr le).eq_or_lt.elim (fun e => .inr ⟨e,le_of_not_gt (List.not_lt_nil _)⟩) Or.inl
  | cons _ _ ih => exact List.cons_le_cons _ ih

/-- 上层移号保留每一实际底树位置，纵使同一实父新增了数行。 -/
theorem below_shift (s : A.Slide B q d x) (u : q < i) (l : i < x) :
    B.BelowCol (q+d) (i+d) ↔ A.BelowCol q i := by
  rw [← push_right u.le,← push_at]
  constructor
  · rintro ⟨_,b⟩
    obtain ⟨_,h,v,_⟩ := s.back l u (.last s.strict q) b
    exact ⟨h,v⟩
  rintro ⟨_,b⟩
  exact ⟨_,s.carry l b⟩

theorem sites_shift (s : A.Slide B q d x) :
    sites B (q+d) (x+d) = (sites A q x).map (· + d) := by
  induction x with
  | zero => rw [sites_prev (by omega : 0+d ≤ q+d+1),sites_prev (by omega : 0 ≤ q+1)];rfl
  | succ x ih =>
    rcases lt_or_ge q x with u|u
    · rw [show x.succ + d = (x+d)+1 by omega,sites_next,sites_next (x:=x),
        ih (s.restrict (Nat.le_succ _)),below_shift s u (Nat.lt_succ_self _),List.map_append]
      split <;> rfl
    rw [sites_prev (by omega : x.succ+d ≤ q+d+1),sites_prev (by omega : x.succ ≤ q+1)];rfl

/-- 字面父字的移号式。原地址像的付款父不变，新行由上取的同一父承担。 -/
structure CopyAt (A B : Table) (q d i : ℕ) : Prop where
  root : A.BelowCol q i
  moved : B.BelowCol (q+d) (i+d)
  pay : ∀ h k, OY.Pays (col B (i+d)) (h.map (push q d)) (push q d k) ↔
      OY.Pays (col A i) h k
  extra : ∀ g j, OY.Pays (col B (i+d)) g j ↔
      ∃ k h, OY.Pays (col A i) h k ∧ j = push q d k ∧ Loc B j g ∧ Round (push q d) g h
  records : ∀ g j, OY.RecAt (col B (i+d)) g j ↔
      ∃ k h, OY.RecAt (col A i) h k ∧ j = push q d k ∧ g = h.map (push q d)

theorem body_copy (s : A.Slide B q d x) (a : A.n = x) (b : B.n = x+d) :
    body B (q+d) = (sites A q x).map (fun i => parents B (i+d)) ∧
    ∀ i ∈ sites A q A.n, CopyAt A B q d i := by
  constructor
  · rw [body,bodyAt,b,sites_shift s,List.map_map];rfl
  rw [a]
  intro i h
  obtain ⟨l,u⟩ := mem_sites.mp h
  have v := u.left
  refine ⟨u,(below_shift s v l).mpr u,?_,?_,?_⟩
  · intro h k;rw [← push_right v.le];exact OY.slide_pays s l v
  · intro g j;rw [← push_right v.le,OY.slide_round_pays s l v]
    exact exists_congr fun k => exists_congr fun h => and_congr_right fun _ =>
      and_congr_right fun e => by rw [e]
  intro g j;rw [← push_right v.le];exact OY.slide_records s l v

end
end R5Z.Failure
