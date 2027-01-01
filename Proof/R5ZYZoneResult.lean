import R5ZYZoneCriterion
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

open R5Z.Cantor

def CnfLeaf (w z : Word) := ∃ m v, (m,v) ∈ SupportY.scan w ∧
  ∃ t : Expr, t.val = 1 :: 2 :: unbias m v ∧ z ∈ leaves (Cantor.Direct.cnf (normal t).val).term

theorem cnf_iff (k : Internal w) : CnfLeaf w z ↔ Actual w z := by
  constructor
  · rintro ⟨m,v,a,t,e,y⟩
    obtain ⟨u,r,q⟩ := k.zone (scan_zone a)
    obtain rfl := Subtype.ext (e.trans r.symm)
    rw [cnf_leaves (shape a e) q,e] at y;exact ⟨_,_,a,y⟩
  rintro ⟨m,v,a,y⟩
  obtain ⟨t,e,q⟩ := k.zone (scan_zone a)
  exact ⟨_,_,a,t,e,by rw [cnf_leaves (shape a e) q,e];exact y⟩

theorem actual_descent (ε : Epsilon s) (h : Entry s bs) (mem : w ∈ bs)
    (y : Actual w z) : Descends bs w s z := by
  obtain ⟨m,v,a,y⟩ := y
  obtain ⟨t,e,_⟩ := restore ⟨_,(entry_spec ε h).2.2.2,mem⟩ a
  exact log_descent ε h mem a e (by rw [e];exact y)

theorem strict_singleton (p : ∀ c ∈ w :: bs, Internal c) (k : Sorted (w :: bs))
    (m : Strict (w :: bs)) : Strict [w] := by
  have u : Internal w := p _ List.mem_cons_self
  have b := (max_test (fun c h => domain.mpr (p c h)) k).mpr m
  have q : Sorted [w] := List.pairwise_singleton _ _
  apply (max_test (fun c h => domain.mpr ((List.mem_singleton.mp h).symm ▸ u)) q).mp
  intro left c right eq v h
  cases left with
  | nil =>
    obtain ⟨rfl,_⟩ := List.cons.inj eq
    exact b (left:=[]) rfl _ h
  | cons => have z := congrArg List.length eq;simp at z

theorem strict_reduction (p : Internal w) :
    (∀ bs, (∀ c ∈ w :: bs, Internal c) → Sorted (w :: bs) → Strict (w :: bs) → Admissible (w :: bs))
      ↔ (Strict [w] → AnchorCheck w) := by
  constructor
  · intro f b
    exact anchor_necessary (f [] (fun _ h => (List.mem_singleton.mp h).symm ▸ p)
      (List.pairwise_singleton _ _) b)
  intro f bs y k h
  exact (criterion_of_anchor (f (strict_singleton y k h))).mpr ⟨y,k,h⟩

theorem entry_criterion : (∃! s, Epsilon s ∧ Entry s (w :: bs)) ↔
    (∀ c ∈ w :: bs, Internal c) ∧ Sorted (w :: bs) ∧
    (∃ s, RunSupport w s ∧ Start w s) ∧
    ∀ c ∈ w :: bs, ∀ z, CnfLeaf c z → Before (LetterRun.entry z) (w :: bs) := by
  rw [←entry_image,criterion]
  apply and_congr_right;intro y
  simp only [Strict];exact and_congr_right (fun _ => and_congr_right (fun _ =>
    forall_congr' (fun _ => forall_congr' fun h => forall_congr' fun _ =>
      imp_congr (cnf_iff (y _ h)).symm Iff.rfl)))

end R5ZYZone
