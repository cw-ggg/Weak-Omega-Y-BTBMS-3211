import R5ZFrontGateRun
import R5ZFrontGateSyntax
import R5ZCantorLiftFrontierAll

/-! Separation of the entire earlier Y segment by a provisional head. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFrontGate
open R5Z R5Z.Cantor R5ZZoneYRun R5ZRaisedY
open R5Z.Cantor.Codec (words)
open R5Z.Letter (Word)
open R5ZHeadWF (yFace wellY bFace)
open R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipDepth (Machine limit)
open BTBMS (Forest)
variable {f H k : Word} {U : Word → Prop} {v : Option Word}

/-- A missing bound is the exhausted side. -/
def offset (f H : Word) (k : Option Word) :=
  max (max (width f) (width H)) ((k.map width).getD 0)

def projection (f H : Word) (k : Option Word := none) := q (offset f H k) f

theorem projected (a : yFace.Fin f) (s : Shape H) (t : Tagged words (supportLeaves H))
    (b : ∀ z ∈ v, Stable z) :
    ∃ w, projection f H v = some w ∧ (∀ x ∈ w, Stable x) ∧
      (f < H ↔ ∀ x ∈ w, x < H) ∧ (∀ z ∈ v, (f < z ↔ ∀ x ∈ w, x < z)) := by
  have i : width f ≤ offset f H v := (le_max_left _ _).trans (le_max_left _ _)
  have j : width H ≤ offset f H v := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨w,e,r⟩ := total a.1 ((width_iff a.2).mp i)
  refine ⟨w,e,r.terminal,r.test H s ((width_iff t).mp j),?_⟩
  intro z m
  obtain ⟨l,y⟩ := level_zero.mp (b z m)
  have p : width z ≤ offset f H v := by rw [offset,show v = some z from m];exact le_max_right _ _
  exact r.test z (of_real l.1 y) ((width_iff l.2).mp p)

theorem separate (s : Shape H) (t : Tagged words (supportLeaves H)) (b : ∀ z ∈ v, Stable z)
    (h : ∀ x, Stable x → (∀ z ∈ v, x < z) → x < H)
    (a : yFace.Fin f) (p : ∀ z ∈ v, f < z) : f < H := by
  obtain ⟨_,_,r,c,d⟩ := projected a s t b
  exact c.mpr fun x m => h x (r x m) fun z l => (d z l).mp (p z l) x m

theorem bounded (s : Shape H) (t : Tagged words (supportLeaves H)) (b : Stable k)
    (h : ∀ x, Stable x → x < k → x < H) (a : yFace.Fin f) (p : f < k) : f < H := by
  apply separate (v:=some k) s t (by simpa) _ a (by simpa)
  exact fun x i j => h x i (j k rfl)

theorem exhausted (s : Shape H) (t : Tagged words (supportLeaves H))
    (h : ∀ x, Stable x → x < H) (a : yFace.Fin f) : f < H :=
  separate (v:=none) s t (by simp) (fun x i _ => h x i) a (by simp)

/-- Simultaneous induction needs no assumption that an unpaired head exists. -/
theorem frontier (s : Shape H) (t : Tagged words (supportLeaves H))
    (h : ∀ x, U x → x < H) (a : yFace.Fin f)
    (p : ∀ k, Frontier.First Stable U k → f < k) : f < H := by
  by_cases l : ∀ x, Stable x → U x
  · exact exhausted s t (fun x i => h x (l x i)) a
  obtain ⟨z,j⟩ := Frontier.first (Frontier.well yRun (F:=yFace) wellY) l
  exact bounded s t j.live (fun x i e => h x (j.earlier x i e)) a (p z j)

/-- Use exactly tracks and the comparison with already paired source heads.
    The proposed target has no native return or global validity premise. -/
theorem paired {V : Forest → Prop} {P : Machine Forest Word} {Q : Machine Word Forest}
    {x : Forest} (r : Frontier.Paired bRun yRun bFace yFace P Q V U)
    (j : Frontier.First (bRun.Level bFace 0) V x)
    (s : Shape H) (u : Tracks bFace yFace x H)
    (h : ∀ z, V z → ∀ y, limit bRun yRun P z = some y → y < H)
    (a : yFace.Fin f) (p : ∀ k, Frontier.First Stable U k → f < k) : f < H := by
  have t := (R5ZTipTails.move_indices Codec.forests_ok Codec.words_ok j.live.fin.2 u).1
  refine frontier s t ?_ a p
  intro y i
  obtain ⟨z,e,v,_⟩ := r.back.out y i
  exact h z v y (r.redo y i z e)

/-- What remains after separation is the visible return test on the actual target. -/
theorem finish {V : Forest → Prop} {P : Machine Forest Word} {x : Forest}
    (s : Shape H) (run : Frontier.Trial bRun yRun P V x H) (u : Tracks bFace yFace x H)
    (h : ∀ z, V z → ∀ y, limit bRun yRun P z = some y → y < H) :
    Frontier.Candidate bRun yRun bFace yFace P V x H ↔ R5ZRenameY.Visible H :=
  ⟨fun c => (real_iff s).mp c.real,fun v => ⟨run,(real_iff s).mpr v,u,h⟩⟩

/-- The freshly created head with no material needs no prior matching. -/
theorem minimum (s : Shape H) : [4] < H := by
  obtain ⟨g,rfl,_,n,_⟩ := s
  cases e : render g with
  | nil => exact (n e).elim
  | cons => exact .cons .nil

/-- Exact domain of the one-sided criterion, including exhaustion. -/
theorem initial_iff (i : Frontier.Initial Stable U) (s : Shape H)
    (t : Tagged words (supportLeaves H)) : (∀ x, U x → x < H) ↔
      ∀ f, yFace.Fin f → (∀ k, Frontier.First Stable U k → f < k) → f < H := by
  refine ⟨fun h _ => frontier s t h,fun h x a => h x (i.mem a).fin ?_⟩
  exact fun _ j => j.above i a
end R5ZFrontGate
