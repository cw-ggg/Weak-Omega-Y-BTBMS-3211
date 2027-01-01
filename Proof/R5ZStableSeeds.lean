import R5ZStableSeedsRun

/-! 四位族的两个实际叶查询和精确输入范围。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5ZStableSeeds
open R5Z.Cantor R5Z.Cantor.Queries
open R5ZStableScanY (line)
open R5TriProbe (L R node)
open Heads (Forward Backward fromY fromBT)
open LiftRun (toB toY)
open R5Translator (EqualRank)
open BTBMS (Forest)
open OmegaY.PTO (b)
open Pairs (word seed display tower)
open Form
open scoped Ordinal
variable {j k : ℕ} {r : Forward} {s : Backward}

theorem scoreB (k : ℕ) : B.score (L k) = b (k+1) := (B.read (node k)).trans (rank k).symm

theorem normalB (l : j ≤ k) : Normal B.score (tower (L k) (L j)) := by
  have n (i) : Normal B.score (atom (L i)) := .leaf (fixedB i)
  refine .add (.add (n k) (n j) ?_ (by simp)) .empty (fun _ m => (List.not_mem_nil m).elim) (by simp)
  intro u m
  obtain rfl := List.mem_singleton.mp m
  rw [val_atom,val_atom,scoreB,scoreB,rank,rank]
  exact R5TriProbe.increasing_L.monotone l

theorem forms (l : j ≤ k) : EqualRank (word k j) (display k j) ∧
    (Codec.words.read (word k j)).term = tower (seed k) (seed j) ∧
    (Codec.forests.read (display k j)).term = tower (L k) (L j) := by
  obtain ⟨x,e,p⟩ := Pairs.value l (R5Z.StrongRun.strong_seed j)
  obtain ⟨y,h,q⟩ := BT.write (normalB l) 3 le_rfl
  have f : y.val.val = display k j := h.symm.trans (Pairs.spelled k j)
  have a : val B.score (tower (L k) (L j)) = ω ^ (b (k+1) + b (j+1)) := by
    simp only [tower,val_more,val_zero,val_atom,scoreB,R5PointWeak.seed_fixed,add_zero]
  refine ⟨⟨x,y,e,f,p.trans (q.trans a).symm⟩,?_,?_⟩
  · rw [← e];exact Normal.unique Y.identify (Codec.words_ok.read x).1 (Pairs.shape l)
      ((Codec.words_ok.read x).2.trans (p.trans (Pairs.evaluated _ _).symm))
  rw [← f];exact Normal.unique B.identify (Codec.forests_ok.read y).1 (normalB l)
    ((Codec.forests_ok.read y).2.trans q)

theorem four_outer (l : j ≤ k)
    (e : r (line k) = some (headB k)) (f : s (headB k) = some (line k))
    (u : r (line j) = some (headB j)) (v : s (headB j) = some (line j)) :
    fromY (toB r) (word k j) = some (display k j) ∧
    fromBT (toB r) (toY s) (display k j) = some (word k j) ∧ EqualRank (word k j) (display k j) := by
  obtain ⟨a,y,z⟩ := forms l
  refine and_assoc.mp ⟨exchange a ?_,a⟩
  rw [y,z]
  exact .join (.join (.entry ⟨send_seed e,back_seed f⟩) (.entry ⟨send_seed u,back_seed v⟩)) .empty

theorem four_run (l : j ≤ k) :
    fromY (toB forward) [1,k+3,2,j+5] = some (display k j) ∧
    fromBT (toB forward) (toY backward) (display k j) = some [1,k+3,2,j+5] ∧
    EqualRank [1,k+3,2,j+5] (display k j) :=
  four_outer l (forward_head k) (backward_head k) (forward_head j) (backward_head j)

theorem four_graph (k j : ℕ) (d : Forest) :
    fromY (toB forward) [1,k+3,2,j+5] = some d ↔ j ≤ k ∧ d = display k j := by
  constructor
  · intro h
    have t := h
    unfold fromY checkY at t
    split at t
    · next p =>
      have l : j ≤ k := Pairs.exact_window.mp ((Weak.valid_iff _).mp p)
      exact ⟨l,Option.some.inj (h.symm.trans (four_run l).1)⟩
    contradiction
  rintro ⟨l,rfl⟩;exact (four_run l).1

theorem four_inverse (k j : ℕ) (d : Forest) :
    fromBT (toB forward) (toY backward) d = some [1,k+3,2,j+5] ↔ j ≤ k ∧ d = display k j := by
  constructor
  · intro h;exact (four_graph k j d).mp (checked.mp h).2
  rintro ⟨l,rfl⟩;exact (four_run l).2.1
end R5ZStableSeeds
