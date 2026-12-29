import YNext.Fibre
import YNext.Quiet

/-! HZY §7. The length parameter counts the rows after the triple. -/
namespace R5TriHoriz
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext

structure Strip (X : Diagram) (q p v n : ℕ) : Prop where
  base : line X v = three q p v
  tail : ∀ i, 0 < i → i ≤ n → line X (v+i) = quad q p v (v+i)

variable {X Y : Diagram} {k : Block} {q p v n i j : ℕ}

theorem Strip.shorten (s : Strip X q p v n) (h : i ≤ n) : Strip X q p v i :=
  ⟨s.base, fun a ha hi => s.tail a ha (hi.trans h)⟩

theorem Strip.congr (s : Strip X q p v n)
    (e : ∀ j, v ≤ j → j ≤ v+n → line Y j = line X j) : Strip Y q p v n := by
  refine ⟨(e v le_rfl (by omega)).trans s.base, ?_⟩
  intro a ha hi
  exact (e _ (by omega) (by omega)).trans (s.tail a ha hi)

theorem Strip.lift (s : Strip X q p v n) (f : X <+: Y) (l : 0 < v) (u : v+n ≤ X.length) :
    Strip Y q p v n :=
  s.congr fun _ a b => lineInitial f (b.trans u) (l.trans_le a)

theorem Strip.trim (s : Strip X q p v n) (f : Y <+: X) (l : 0 < v) (u : v+n ≤ Y.length) :
    Strip Y q p v n :=
  s.congr fun _ a b => (lineInitial f (b.trans u) (l.trans_le a)).symm

structure Copied (k : Block) (q p v n : ℕ) : Prop where
  strip : Strip (out k) (k.φ q) (k.φ p) (k.φ v) n
  width_zero : width k v = 0
  pad : ∀ i, i ≤ n → k.pad (v+i) = []
  consecutive : ∀ i, i ≤ n+1 → k.φ (v+i) = k.φ v+i
  bound : k.φ v+n ≤ (out k).length
  before : ∀ j, v+n < j → k.φ v+n < k.φ j

theorem Strip.copy (s : Strip k.X q p v n) (h : AtBlock k) (l : k.P ≤ v)
    (u : v+n < k.X.length) : Copied k q p v n := by
  have hi : v < k.X.length := by omega
  have b : k.row v = three q p v := s.base
  have w := Exact.thin_width h l hi (by rw [b]; exact Nat.le_refl 2)
  have pad : ∀ i, i ≤ n → k.pad (v+i) = [] := by
    intro i t
    rcases Nat.eq_zero_or_pos i with rfl|pos
    · rw [Nat.add_zero,h.pad_eq l hi,b,if_pos rfl]
    have e : k.row (v+i) = quad q p v (v+i) := s.tail i pos t
    have z := Exact.pad_width h (h.complex (v:=v+i) (by omega) (by omega)
      (by rw [e]; exact Nat.lt_succ_self 1))
    rw [e,show (quad q p v (v+i)).center = v by rfl,w] at z
    exact List.length_eq_zero_iff.mp z
  have addr : ∀ i, i ≤ n+1 → k.φ (v+i) = k.φ v+i := by
    intro i t
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [←Nat.add_assoc,h.step (i:=v+i) (by omega),pad i (by omega),
        List.length_nil,Nat.add_zero,ih (by omega),Nat.add_assoc]
  refine ⟨⟨h.keeps_three l hi b,?_⟩,w,pad,addr,?_,?_⟩
  · intro i pos t
    have e : k.row (v+i) = quad q p v (v+i) := s.tail i pos t
    rw [←addr i (by omega),h.keeps (by omega) (by omega)
      (by rw [e]; exact Nat.le_refl 2) (pad i t),e]
    rfl
  · rw [←addr n (by omega)]
    exact h.in_φ (by omega) u
  intro j t
  rw [←addr n (by omega)]
  exact Exact.blocks_ordered h (by omega) t (Nat.zero_le _)

#print axioms Strip.shorten
#print axioms Strip.congr
#print axioms Strip.lift
#print axioms Strip.trim
#print axioms Strip.copy
end R5TriHoriz
