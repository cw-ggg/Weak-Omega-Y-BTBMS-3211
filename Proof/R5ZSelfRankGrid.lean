import R5ZSelfRankOrder
/-! 以稀疏表证书核验九位原词，逐列读提升后的锚和预测。 -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
namespace R5ZSelfRank
open OmegaY.Normalization.Scale Machine Table
open R5ZSelfReadY (original)
open R5Z.LetterRun R5Z.StrongRun
open R5ZSelfWriteY (Valid represent)
open R5ZFullWriteY (digits_eq)

def grid : Grid :=
  let g := some (bare 0 0)
  let p := [some (bare 0 1)]
  let a := [g,none,none,none]
  let b := a ++ [some (bare 4 1)]
  let c := b ++ [some (bare 5 0),g]
  [[],p,p ++ [some (bare 1 1)],[g,g,g],a,b,b ++ [some (bare 5 1)],c,c ++ [some (bare 7 0)]]

theorem cert : Valid grid := by unfold Valid;decide +kernel
theorem digits : R5Z.LetterRun.decode grid = original := by rw [digits_eq];decide +kernel

theorem table : Records (code src.val) (restore grid) := by
  obtain ⟨x,h,_,_,e⟩ := represent cert
  have f : x = src.val := Subtype.ext (h.trans (digits.trans left.symm))
  rw [←e,←f]
  exact restore_records (quickInput_ok x)

def M := (restore grid).cols

def a (x : ℕ) := [0,0,1,0,0,4,5,5,7][x]?.getD 0

def same (c d : Col) (i : ℕ) := (∀ p ∈ c, p.2 < i → p ∈ d) ∧ (∀ p ∈ d, p.2 < i → p ∈ c)

theorem same_iff {A B : Table} {u v i : ℕ} {c d : Col} (h : Reads A u c) (k : Reads B v d) :
    same c d i ↔ agree c d i := by
  rw [agree_iff h k]
  constructor
  · rintro ⟨f,g⟩ r j l
    exact ⟨fun b => k.mp (f _ (h.mpr b) l),fun b => h.mp (g _ (k.mpr b) l)⟩
  intro e
  exact ⟨fun ⟨_,_⟩ b l => k.mpr ((e l).mp (h.mp b)),fun ⟨_,_⟩ b l => h.mpr ((e l).mpr (k.mp b))⟩

theorem shown : Shows (code src.val) M 9 := by
  have t := table.shows
  rw [←table.len] at t;exact t

theorem returning (x : ℕ) (h : 0 < x) (l : x < 9) : anchor M x = a x := by
  have g : ∀ i ∈ List.range 9, 0 < i → a i < i ∧ same (M (a i)) (M i) (a i) ∧
      ∀ j ∈ List.range 9, a i < j → j < i → ¬ same (M j) (M i) j := by
    unfold same;decide +kernel
  obtain ⟨u,v,t⟩ := g x (List.mem_range.mpr l) h
  exact OneY.Normalization.Machine.last_eq u
    ((same_iff (shown (u.trans l)) (shown l)).mp v) fun j r s b =>
      t j (List.mem_range.mpr (s.trans l)) r s ((same_iff (shown (s.trans l)) (shown l)).mpr b)

theorem reject : ∀ x ∈ List.range 8, 0 < x →
    ¬ ((x - a x ∣ 9-x) ∧ ∀ j ∈ List.range 9, x < j →
      same (predicted M (a x) (x - a x) j) (M j) j) := by
  unfold same;decide +kernel

theorem lastRoot : peak (M 8) 8 = 7 := by decide +kernel
end R5ZSelfRank
