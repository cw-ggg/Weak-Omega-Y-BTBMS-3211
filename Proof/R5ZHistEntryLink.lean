import R5ZHistPendingMain
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

/-- 按实际栈取门，核对整笔回复（含原父余串）。首次纯口另由最高档约束。 -/
def Link (A : Stack) (x : ℕ) (s : List Key) (P : Stack) (c : Column) : Prop :=
  port (PhysBT.read A x) s = true ∧ priceRow (x+1+P.length) c = reply x (PhysBT.read A x) s

def Exact (A : Stack) (D : Forest) (s : List Key) : Prop :=
  ∀ B x P c R, (A ++ B).length = x+1 → D.cols = B ++ (P ++ c::R) →
    Public (A ++ B) x → Link (A ++ B) x s P c → LocalTest (A ++ B) x s P c R

theorem ofTable (h : Table A D s) : Exact A D s := fun _ _ _ _ _ pos e _ _ => h.law _ _ _ _ _ pos e

/-- 栈顶可能由撤冠形成。只同步尚未办理的键所见的门和余串。 -/
def Sync (w d : ℕ) (A B : Stack) (s : List Key) : Prop :=
  ∀ x, A.length = x+1 → port (PhysBT.read B (x+d)) s = port (PhysBT.read A x) s ∧
    rest (PhysBT.read B (x+d)) s = moved w d (rest (PhysBT.read A x) s)

theorem movedPort (r : Row Key) (w d : ℕ) (s : List Key) :
    port (moved w d r) (fees w d s) = port r s := by
  rw [port,port]
  by_cases h : hit r s
  · rw [if_pos ((moved_hit _ _ _ _).mpr h),if_pos h]
  rw [if_neg (mt (moved_hit _ _ _ _).mp h),if_neg h,BT.g,BT.g,moved_rest]
  cases rest r s with
  | nil => rfl
  | cons a R => simp only [moved,List.map_cons,List.head?_cons,Option.map_some,stepSlot,moved_fine]

theorem sameRow (er : Early w s) (d : ℕ) (r : Row Key) :
    port (moved w d r) s = port r s ∧ rest (moved w d r) s = moved w d (rest r s) := by
  have f : fees w d s = s := early_fixed _ le_rfl er
  simpa only [f] using And.intro (movedPort r w d s) (moved_rest w d r s)

theorem Sync.push (h : Sync w d A B s) (gap : Gap w d A B) (er : Early w s) (U : Stack) :
    Sync w d (A ++ U) (B ++ U.map (move w d)) s := by
  cases U with
  | nil => simpa using h
  | cons a U =>
    intro x pos
    have lo : A.length ≤ x := by simp at pos;omega
    have z := stack_read (B := a::U) gap.start gap.len lo (by omega)
    rw [shiftVal,if_pos (gap.start.trans lo)] at z
    rw [z];exact sameRow er _ _

theorem Link.raised (h : Link A x s P c) (u : Sync w d A B s) (pos : A.length=x+1)
    (base : w ≤ x) (er : Early w s) : Link B (x+d) s (P.map (move w d)) (move w d c) := by
  have m := moved_inner d (show w ≤ x+1+P.length by omega) c
  unfold PhysBT.row at m
  have k := moved_bill w d x s
  rw [shiftVal,if_pos base,show fees w d s = s from early_fixed _ le_rfl er] at k
  refine ⟨(u x pos).1.trans h.1,?_⟩
  rw [List.length_map,show x+d+1+P.length=x+1+P.length+d by omega,m,h.2,reply,reply,k,(u x pos).2,
    moved,List.map_append]

theorem syncRead (h : Host A b) (early : Early A.length Q) (er : Early A.length s) (P : Stack) :
    Sync (A.length+1) P.length (receive A b Q) (A ++ [b] ++ (P ++ [History.crown A.length b Q P])) s := by
  intro x pos
  have e : x = A.length+1 := by simp [receive] at pos;omega
  subst x
  have z := moved_inner P.length (Nat.le_refl (A.length+1)) (headColumn A.length (A.length+1) b Q)
  unfold PhysBT.row at z
  rw [crown_shift h.ear early] at z
  rw [receive,← List.append_assoc,show A.length+1+P.length=(A ++ [b] ++ P).length by simp only [List.length_append,List.length_singleton],
    read_end,List.length_append,List.length_append,List.length_singleton,z,
    show A.length+1=(A ++ [b]).length by simp,read_end,List.length_append,List.length_singleton]
  exact sameRow (earlyNext er) _ _

theorem syncWrite (h : Host A b) (a : KeyOK A.length Q) (k : KeyOK A.length s) (lt : Q < s) :
    Sync A.length 1 (A ++ [b]) (receive A b Q) s := by
  intro x pos
  have e : x = A.length := by simp at pos;omega
  subst x
  have u := higherRest a.2.2 a.1 k.1 lt b
  rw [receive,show A.length+1=(A ++ [b]).length by simp,read_end,read_end,List.length_append,List.length_singleton]
  have r := (sameRow k.2.2 1 (priceRow A.length b)).2
  rw [moved_old _ le_rfl h.ear] at r
  exact ⟨u.1,u.2.trans r⟩

theorem activeShift (gap : Gap w d A B) (root : ∀ z, A.length=z+1 → Public B (z+d))
    (pos : (A ++ U).length = x+1) (pub : Public (A ++ U) x) :
    Public (B ++ U.map (move w d)) (x+d) := by
  rcases List.eq_nil_or_concat U with rfl|⟨P,c,rfl⟩
  · simp only [List.append_nil,List.map_nil] at pos ⊢;exact root x pos
  rw [List.concat_eq_append,← List.append_assoc,List.length_append,List.length_singleton,List.length_append] at pos
  rw [List.concat_eq_append,← List.append_assoc] at pub
  have act := (gap.active P c).mp (by rw [Active,show A.length+P.length=x by omega];exact pub)
  rw [List.concat_eq_append,List.map_append,List.map_singleton,← List.append_assoc]
  rw [Active,List.length_map,gap.len,show A.length+d+P.length=x+d by omega] at act
  exact act

theorem activeRead (h : Host A b) (k : KeyOK A.length Q) (P : Stack) (z : ℕ) (l : (receive A b Q).length=z+1) :
    Public (A ++ [b] ++ (P ++ [History.crown A.length b Q P])) (z+P.length) := by
  have act := (gap_insert h.sound (by simp) P).active [] (headColumn A.length (A.length+1) b Q)
  have y := crown_public h k.2.2 k.1 k.2.1
  simp only [Active,List.append_nil,List.length_nil,List.map_nil,Nat.add_zero] at act
  rw [← List.append_assoc,show z+P.length=(A ++ [b] ++ P).length by simp [receive] at l;simp;omega]
  have a := act.mp y
  rw [show (A ++ [b]).length=A.length+1 by simp,crown_shift h.ear k.2.2] at a;exact a
end R5Z.HistEntry
