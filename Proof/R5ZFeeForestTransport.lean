import R5ZFeeForestReview
/-! 共同片与移号片都只需逐个树根检查内料，普通尾只在无名根处查。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {q d f m i u v x y n : ℕ} {g h : Addr}
    {γ β ν : Type} {P Q : Parts γ β ν} {L : List ℕ} {a b : ℕ → Option ℕ}

def Fields (P Q : Parts γ β ν) (u v d i : ℕ) (a : Option ℕ) : Prop :=
  match a with
  | none => Q.ordinary (u+d) (i+d) (v+d) = P.ordinary u i v
  | some _ => Q.core (i+d) = P.core i ∧ Q.low (i+d) = P.low i

theorem fields_map (a : Option ℕ) (σ : ℕ → ℕ) :
    Fields P Q u v d i (a.map σ) ↔ Fields P Q u v d i a := by
  cases a <;> rfl

def Carries (A : Table) (P Q : Parts γ β ν) (m u v d : ℕ) :=
  ∀ ⦃i⦄, Direct A u i → i < v → Fields P Q u v d i (absName A m v i)

def Common (A : Table) (P Q : Parts γ β ν) (z : ℕ) :=
  ∀ ⦃m u v⦄, Site A m u v → v ≤ z → Carries A P Q m u v 0

def Later (A : Table) (P Q : Parts γ β ν) (q d : ℕ) :=
  ∀ ⦃f m h u v⦄, Copy A f m h u v → q < f → Carries A P Q m u v d

variable [LinearOrder ν] [OrderBot ν]

theorem scan_move (t : ∀ i ∈ L, b (i+d) = a i) (w : ∀ i ∈ L, Fields P Q u v d i (a i)) :
    scan Q b (u+d) (v+d) (L.map (· + d)) = scan P a u v L := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons,scan_step,scan_step,t i List.mem_cons_self]
    have s := w i List.mem_cons_self
    cases k : a i with
    | none => rw [k] at s;exact congrArg (fun z => toLex ([],z)) s
    | some j =>
      rw [ih (fun _ y => t _ (List.mem_cons_of_mem _ y)) (fun _ y => w _ (List.mem_cons_of_mem _ y))]
      rw [k,Fields] at s
      simp only [join,twig,s.1,s.2]

theorem roots_before (s : A.Same B n) (l : v ≤ n) (u x : ℕ) : roots A u x v = roots B u x v := by
  rw [roots,roots]
  apply List.filter_congr
  intro i t
  have k := List.mem_range'_1.mp t
  have e : i < n := by omega
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  simp only [Direct,BelowCol,s e]

theorem roots_later (w : Window A B q d g) (l : v ≤ q+d+1) (k : q ≤ u) (t : u < x) :
    roots B (u+d) (x+d) (v+d) = (roots A u x v).map (· + d) := by
  apply List.Pairwise.eq_of_mem_iff (roots_sorted _ _ _ _)
    (List.pairwise_map.mpr ((roots_sorted _ _ _ _).imp (fun a => Nat.add_lt_add_right a d)))
  intro i
  rw [roots_mem,List.mem_map]
  constructor
  · rintro ⟨a,b,c⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ i)
    rw [← push_right k] at c
    refine ⟨j,roots_mem.mpr ⟨by omega,by omega,?_⟩,rfl⟩
    exact (FeeStar.direct w.slide (by omega) (by omega) u).mp c
  rintro ⟨j,t',rfl⟩
  obtain ⟨a,b,c⟩ := roots_mem.mp t'
  refine ⟨by omega,by omega,?_⟩
  rw [← push_right k]
  exact (FeeStar.direct w.slide (by omega) (by omega) u).mpr c

theorem common_scan (k : A.Same B n) (p : Place A m u v) (l : v ≤ n) (t : u < x)
    (w : Carries A P Q m u v 0) :
    scan Q (rel B m v) u v (roots B u x v) = scan P (rel A m v) u v (roots A u x v) := by
  rw [← roots_before k l]
  have s : (roots A u x v).map (· + 0) = roots A u x v := by simp
  conv => lhs; rw [← s]
  apply scan_move (d:=0)
  · intro i b
    obtain ⟨c,r,_⟩ := roots_mem.mp b
    unfold rel
    exact (tag_before k (by omega) ((p.before.trans t).trans (by omega)) _).symm
  intro i b
  obtain ⟨_,r,a⟩ := roots_mem.mp b
  rw [← fields_map _ (rankTag (unrank A m)),rel,expand_body]
  exact w a r

theorem Common.shared (k : A.Same B (q+d)) (s : Anchors A) (o : A.Ordered)
    (c : Returns A) (w : Common A P Q (q+d)) : SharedFills A q d (fill A P) (fill B Q) := by
  intro f m h u v t a b l r
  have z : Site A m u v := ⟨f,h,t,a,b⟩
  have p := c.place s o z
  have i : Direct A u (u+1) := ⟨(p.block.span _).mpr ⟨Nat.lt_succ_self _,r⟩,
    fun ⦃_⦄ t => Nat.lt_succ_iff.mp t.left⟩
  have e := common_scan k p l (by omega : u < u+1+1) (w z l)
  have t := tag_before k (r.trans_le l) (p.before.trans (by omega)) v
  have h := w z l i r
  rw [absName,← expand_body,fields_map,Nat.add_sub_cancel] at h
  simp only [EqualFill,fill,rel,Nat.add_sub_cancel]
  rw [e,← t]
  cases a : bodyTag A m u v with
  | none => rw [a] at h;exact ⟨Eq.symm h,fun u => by contradiction⟩
  | some x => rw [a,Fields] at h;exact ⟨rfl,fun _ => ⟨h.1.symm,h.2.symm,rfl⟩⟩
end
end R5Z.Fee.Pieces.Forest
