import R5ZSelfPeakTransfer
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZSelfPeak
open OneY OneY.Numeric OneY.Normalization OneY.PairPTO Native Native.Blocks R5ZHZYMountain
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5PointAnchor (gen)
local notation "C" => R5PointAnchor.code
variable {s : ZeroY.Expr} {z : RootAddress} {i u r v p n b j : ℕ} {H W : ℕ → Prop} {B D : Cut}

theorem Mdiag (l : v < length (row n)) : T (row n) 1 v v = min (v-1) 2 + 1 := by
  change score (graph (row n) 1) v v = _
  rw [score_diag,(heights n v l).1]

theorem early (l : v < length (row n)) (pv : p ≤ v) (u : p < 4) :
    T (row n) i p v = T strong i p (min v 4) := by
  let b := v-4
  let j := min v 4
  have eq : shifted strong ⟨1,2,4⟩ b j = v := by
    change (if j < 4 then j else j+b*1) = v
    simp only [j,b,Nat.mul_one];split <;> omega
  have f : shifted strong ⟨1,2,4⟩ b p = p := if_pos u
  have a := same_score (i:=i) bad (show p ≤ j by unfold j;omega)
    (show j < last strong by change j < 5;unfold j;omega)
    (show shifted strong ⟨1,2,4⟩ b j < length (expand strong n) by rwa [eq])
  rw [eq,f,lifted,Blocks.raised,if_neg (by intro h;exact u.not_ge h.1.2.1)] at a
  exact a

theorem baseHigh (l : v < length (row n)) (pv : p < v) (z : 0 < T (row n) 2 p v) :
    v = 3 ∧ p = 2 ∧ T (row n) 2 p v = 1 := by
  have f := (score_valid (graph (row n) 2) _).strict pv l
  rw [score_diag,(heights n v l).2] at f
  change 0 < score (graph (row n) 2) p v at z
  have h : v = 3 := by split at f <;> omega
  subst v
  change 0 < T (row n) 2 p 3 at z
  rw [early l pv.le (by omega)] at z ⊢
  rcases (show p=0 ∨ p=1 ∨ p=2 by omega) with rfl|rfl|rfl
  · exact (by decide +kernel : ¬0 < T strong 2 0 (min 3 4)) z |>.elim
  · exact (by decide +kernel : ¬0 < T strong 2 1 (min 3 4)) z |>.elim
  decide +kernel

theorem under (l : v < length (row n)) (pv : p < v) (z : 0 < T (row n) 1 p v) :
    2 ≤ T (row n) 0 p p := by
  rcases Nat.eq_zero_or_pos p with rfl|pos
  · rw [early l pv.le (by decide)] at z
    have b : ∀ j ∈ List.range 5, 0 < j → T strong 1 0 j = 0 := by decide +kernel
    rw [b _ (List.mem_range.mpr (by omega)) (by omega)] at z;omega
  rcases lt_or_ge p 4 with u|u
  · rw [early (pv.trans l) le_rfl u,min_eq_left u.le]
    rcases (show p=1 ∨ p=2 ∨ p=3 by omega) with rfl|rfl|rfl <;> decide +kernel
  have eq : shifted strong ⟨1,2,4⟩ (p-4) 4 = p := by
    change 4+(p-4)*1=p;omega
  have a := same_score (i:=0) bad le_rfl (by decide : 4 < last strong)
    (show shifted strong ⟨1,2,4⟩ (p-4) 4 < length (expand strong n) by rw [eq];exact pv.trans l)
  rw [eq,lifted,Blocks.raised_cut _ (by decide)] at a
  rw [row,a];exact (show 2 ≤ T strong 0 4 4 by decide +kernel).trans (Nat.le_add_right ..)

def flag (v : ℕ) := 3 ≤ v

theorem protect (n : ℕ) : Guard (T (row n)) flag (length (row n)) := by
  refine ⟨scores_valid _ _ _,fun _ _ h l => under l h,?_⟩
  intro p v pv l z
  obtain ⟨rfl,rfl,e⟩ := baseHigh l pv z
  refine ⟨e,by unfold flag;decide,by intros;omega,?_,length (row n)-1,by omega,by omega,?_,?_⟩
  · intro j j3 w;rw [early w j3.le (by decide),min_eq_right (by omega)]
    decide +kernel
  · intro i j _ _ _ _;omega
  intro j j2 w _
  rw [Mdiag (by omega),Mdiag (by omega)];unfold flag;omega

theorem noRaise (n : ℕ) : Cold (T (row n)) flag (length (row n)) := by
  intro p v pv l z
  have b := (protect n).M.strict pv l
  rw [Mdiag l] at b
  rw [Mdiag (pv.trans l)];unfold flag at z;omega
end R5ZSelfPeak
