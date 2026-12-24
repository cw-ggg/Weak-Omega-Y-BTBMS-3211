import R5WPricesStrict
import R5WKeysBuild

/-! Split a padded decreasing word into fixed bands. A band is read at
its own origin, including when it is empty. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WPrices
open R5WInternal R5WChanges OneY.PairPTO.ACA Classical
open R5WBlocks (shift_strict shift_onto zero_le)
noncomputable section
variable {N A C : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  [LinearOrder A] [LinearOrder C] {n : Nat}

structure Alphabet (A C : Type) [LinearOrder A] [LinearOrder C] where
  cap : Nat → A
  strict : StrictMono cap
  strip : Nat → A → C
  mono : ∀ j, StrictMonoOn (strip j) (Set.Ico (cap j) (cap (j+1)))

namespace Alphabet
variable (F : Alphabet A C) {u v : N → WithBot A} {i j k l : N}

def lo (d : Nat) : WithBot A := ↑(F.cap d)

theorem lt : StrictMono F.lo := fun _ _ h => WithBot.coe_lt_coe.mpr (F.strict h)

def Start (u : N → WithBot A) (d : Nat) (s : N) := ∀ k, k < s ↔ F.lo (d+1) ≤ u k

def extract (d : Nat) (a : WithBot A) : WithBot C :=
  if F.lo d ≤ a then WithBot.map (F.strip d) a else ⊥

def slot (u : N → WithBot A) (d : Nat) (s t : N) := F.extract d (u (add R s t))

theorem extract_lt (d : Nat) {x y : WithBot A} (l : x < y) (b : F.lo d ≤ y)
    (h : y < F.lo (d+1)) : F.extract d x < F.extract d y := by
  obtain ⟨a,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ((WithBot.bot_lt_coe (F.cap d)).trans_le b))
  unfold extract
  rw [if_pos b,WithBot.map_coe]
  split
  · next e =>
    obtain ⟨t,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ((WithBot.bot_lt_coe (F.cap d)).trans_le e))
    rw [WithBot.map_coe,WithBot.coe_lt_coe]
    exact F.mono d ⟨WithBot.coe_le_coe.mp e,WithBot.coe_lt_coe.mp (l.trans h)⟩
      ⟨WithBot.coe_le_coe.mp b,WithBot.coe_lt_coe.mp h⟩ (WithBot.coe_lt_coe.mp l)
  exact WithBot.bot_lt_coe _

variable {F} {d : Nat}

omit [Zero N] in
theorem common (s : F.Start u d i) (t : F.Start v d j) (h : ∀ l < k, u l = v l)
    (a : u k < F.lo (d+1)) (b : v k < F.lo (d+1)) : i = j ∧ i ≤ k := by
  have x := le_of_not_gt fun l => a.not_ge ((s k).mp l)
  have y := le_of_not_gt fun l => b.not_ge ((t k).mp l)
  refine ⟨le_antisymm (le_of_not_gt fun l => ?_) (le_of_not_gt fun l => ?_),x⟩
  · exact ((t j).mpr (((s j).mp l).trans_eq (h _ (l.trans_le x)))).false
  exact ((s i).mpr (((t i).mp l).trans_eq (h _ (l.trans_le y)).symm)).false

theorem earlier (s : F.Start u d i) (t : F.Start v d j) (a : Antitone u) (b : Antitone v)
    (h : ∀ l < k, u l = v l) (x : u k < F.lo d) (y : v k < F.lo d) :
    F.slot R u d i = F.slot R v d j := by
  have inc := F.lt (Nat.lt_succ_self d)
  obtain ⟨rfl,_⟩ := common s t h (x.trans inc) (y.trans inc)
  funext w
  unfold slot
  rcases lt_or_ge (add R i w) k with e|e
  · rw [h _ e]
  rw [extract,extract,if_neg ((a e).trans_lt x).not_ge,if_neg ((b e).trans_lt y).not_ge]

theorem pivot (s : F.Start u d i) (t : F.Start v d j) (h : ∀ l < k, u l = v l)
    (x : u k < v k) (y : F.lo d ≤ v k) (z : v k < F.lo (d+1)) :
    Diff (F.slot R u d i) (F.slot R v d j) := by
  obtain ⟨rfl,b⟩ := common s t h (x.trans z) z
  obtain ⟨w,e⟩ := shift_onto R i k b
  refine ⟨w,fun l m => ?_,?_⟩
  · rw [slot,slot,h _ ((shift_strict R i m).trans_eq e)]
  rw [slot,slot,e]; exact F.extract_lt d x y z

theorem band {a : WithBot A} (x : F.lo 0 ≤ a) (y : a < F.lo (n+1)) :
    ∃ d ≤ n, F.lo d ≤ a ∧ a < F.lo (d+1) := by
  induction n with
  | zero => exact ⟨_,le_rfl,x,y⟩
  | succ n ih =>
    rcases lt_or_ge a (F.lo (n+1)) with l|l
    · obtain ⟨d,e,p⟩ := ih l
      exact ⟨d,Nat.le.step e,p⟩
    exact ⟨_,le_rfl,l,y⟩

structure Split (F : Alphabet A C) (n : Nat) (u : N → WithBot A) where
  start : Fin (n+1) → N
  spec : ∀ i, F.Start u (n-i.val) (start i)
  anti : Antitone u
  bound : ∀ t, u t ≠ ⊥ → F.lo 0 ≤ u t ∧ u t < F.lo (n+1)

def Split.tails (s : F.Split n u) (i : Fin (n+1)) := F.slot R u (n-i.val) (s.start i)

theorem Split.compare (s : F.Split n u) (t : F.Split n v) (l : Diff u v) :
    ∃ i, (∀ j < i, s.tails R j = t.tails R j) ∧ Diff (s.tails R i) (t.tails R i) := by
  obtain ⟨k,h,x⟩ := l
  obtain ⟨a,b⟩ := t.bound k (ne_bot_of_gt x)
  obtain ⟨d,m,y,z⟩ := band a b
  let i : Fin (n+1) := ⟨n-d,by omega⟩
  have e : n-i.val = d := by simp only [i]; omega
  refine ⟨i,fun j g => ?_,pivot R (s.spec i) (t.spec i) h x (e.symm ▸ y) (by rw [e];exact z)⟩
  have w := z.trans_le (F.lt.monotone (show d+1 ≤ n-j.val by change j.val < i.val at g;omega))
  exact earlier R (s.spec j) (t.spec j) s.anti t.anti h (x.trans w) w
end Alphabet
end
end R5WPrices
