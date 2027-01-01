import R5ZFrontBTGateRun
import R5ZCantorLiftFrontierAll

/-! Separation of the entire earlier BT segment by a provisional head. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFrontBTGate
open R5Z.Cantor R5ZZoneBTRun
open R5Z.Cantor.Codec (forests)
open Weak (Word)
open R5ZHeadWF (bFace wellB yFace)
open R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipDepth (Machine limit)
open BTBMS (Forest Tree)
variable {f H k : Forest} {U : Forest → Prop} {v : Option Forest}

/-- A missing bound is the exhausted side. -/
def offset (f H : Forest) (k : Option Forest) :=
  max (max (width f) (width H)) ((k.map width).getD 0)

def projection (f H : Forest) (k : Option Forest := none) := q (offset f H k) f

theorem projected (a : bFace.Fin f) (s : Shape H) (t : Tagged forests (supportLeaves H))
    (b : ∀ z ∈ v, Stable z) :
    ∃ w, projection f H v = some w ∧ (∀ x ∈ w, Stable x) ∧
      ((∀ x ∈ w, x < H) → f < H) ∧ (∀ z ∈ v, (f < z ↔ ∀ x ∈ w, x < z)) := by
  have i : width f ≤ offset f H v := (le_max_left _ _).trans (le_max_left _ _)
  have j : width H ≤ offset f H v := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨w,e,r⟩ := total a.1 ((width_iff a.2).mp i)
  refine ⟨w,e,r.terminal,r.test H s ((width_iff t).mp j),?_⟩
  intro z m
  obtain ⟨l,_⟩ := level_zero.mp (b z m)
  have p : width z ≤ offset f H v := by rw [offset,show v = some z from m];exact le_max_right _ _
  exact r.bound z (b z m) ((width_iff l.2).mp p)

theorem separate (s : Shape H) (t : Tagged forests (supportLeaves H)) (b : ∀ z ∈ v, Stable z)
    (h : ∀ x, Stable x → (∀ z ∈ v, x < z) → x < H)
    (a : bFace.Fin f) (p : ∀ z ∈ v, f < z) : f < H := by
  obtain ⟨_,_,r,c,d⟩ := projected a s t b
  exact c fun x m => h x (r x m) fun z l => (d z l).mp (p z l) x m

theorem bounded (s : Shape H) (t : Tagged forests (supportLeaves H)) (b : Stable k)
    (h : ∀ x, Stable x → x < k → x < H) (a : bFace.Fin f) (p : f < k) : f < H := by
  apply separate (v:=some k) s t (by simpa) _ a (by simpa)
  exact fun x i j => h x i (j k rfl)

theorem exhausted (s : Shape H) (t : Tagged forests (supportLeaves H))
    (h : ∀ x, Stable x → x < H) (a : bFace.Fin f) : f < H :=
  separate (v:=none) s t (by simp) (fun x i _ => h x i) a (by simp)

/-- Simultaneous induction needs no assumption that an unpaired head exists. -/
theorem frontier (s : Shape H) (t : Tagged forests (supportLeaves H))
    (h : ∀ x, U x → x < H) (a : bFace.Fin f)
    (p : ∀ k, Frontier.First Stable U k → f < k) : f < H := by
  by_cases l : ∀ x, Stable x → U x
  · exact exhausted s t (fun x i => h x (l x i)) a
  obtain ⟨z,j⟩ := Frontier.first (Frontier.well bRun (F:=bFace) wellB) l
  exact bounded s t j.live (fun x i e => h x (j.earlier x i e)) a (p z j)

/-- Use exactly tracks and the comparison with already paired source heads.
    The proposed target has no native return or global validity premise. -/
theorem paired {V : Word → Prop} {P : Machine Word Forest} {Q : Machine Forest Word}
    {x : Word} (r : Frontier.Paired yRun bRun yFace bFace P Q V U)
    (j : Frontier.First (yRun.Level yFace 0) V x)
    (s : Shape H) (u : Tracks yFace bFace x H)
    (h : ∀ z, V z → ∀ y, limit yRun bRun P z = some y → y < H)
    (a : bFace.Fin f) (p : ∀ k, Frontier.First Stable U k → f < k) : f < H := by
  have t := (R5ZTipTails.move_indices Codec.words_ok Codec.forests_ok j.live.fin.2 u).1
  refine frontier s t ?_ a p
  intro y i
  obtain ⟨z,e,v,_⟩ := r.back.out y i
  exact h z v y (r.redo y i z e)

/-- 最小的空双裸头直接比较。 -/
theorem minimum (s : Shape H) : (Tree.node [R5ZFan.doubleRoot] : Forest) < H := by
  obtain ⟨cs,k⟩ := s.clean.1.start
  have ne := (R5ZStableBT.stable_iff.mp s.literal).1
  rw [k,List.tail_cons] at ne
  rw [← R5ZPaste.node_cols H,k,R5Z.Phys.board_lt]
  cases cs with
  | nil => contradiction
  | cons => exact .cons .nil

/-- Exact domain of the one-sided criterion, including exhaustion. -/
theorem initial_iff (i : Frontier.Initial Stable U) (s : Shape H)
    (t : Tagged forests (supportLeaves H)) : (∀ x, U x → x < H) ↔
      ∀ f, bFace.Fin f → (∀ k, Frontier.First Stable U k → f < k) → f < H := by
  refine ⟨fun h _ => frontier s t h,fun h x a => h x (i.mem a).fin ?_⟩
  exact fun _ j => j.above i a
end R5ZFrontBTGate
