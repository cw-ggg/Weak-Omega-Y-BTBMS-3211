import R5ZChainHZYCrest
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5ZChain.HZY.Roof
open OmegaY.Expansion Dynamics OmegaY.Normalization Scale Scale.Table
open OmegaY.PTO (child rho)
open R5Series (G minG)
open OneY.Normalization (push)
open scoped Classical
noncomputable section

theorem peak : ∃ h, (R5Series.board Y).Peak 9 h 7 := by
  obtain ⟨h,i,p⟩ := (split_last (R5Series.board Y) 9).resolve_left nonblank
  have w : (R5Series.board (child Y 1)).n = 11 := by rw [R5Series.board,code_n,len,once];rfl
  rw [R5Series.native Y size p,R5Series.term_n,border] at w
  obtain rfl : i = 7 := by omega
  exact ⟨h,p⟩

abbrev pk := peak.choose_spec
abbrev M (n : ℕ) := R5Series.term pk n

theorem move (n : ℕ) : R5Series.board (child Y n) = M n := R5Series.native Y size pk _

theorem count (n : ℕ) : (child Y n).val.val.length = 9+n*2 := by
  change len (child Y n).val = _;rw [← code_n,← R5Series.board,move,M,R5Series.term_n]

theorem no_link {g : Addr} {i : ℕ} (a : 7 ≤ i) (e : pk.down g i 9) : False := by
  let t := child Y 1
  let B := R5Series.board t
  have col9 : col B 9 = col pk.down 9 := by
    unfold B t;rw [move];apply column_eq;intro b k
    rw [col,col,M,R5Series.term,take_bit,and_iff_right (by decide : 9 < border 9 7 1)]
    exact (R5Series.tiles pk 1).start (by decide : 9 < 9+1)
  have col7 : col B 7 = col (R5Series.board Y) 7 := by
    unfold B t;rw [move];exact (R5Series.term_pre _ _).colEq (by decide)
  obtain ⟨W,w⟩ := supply B 11
  have l : len t.val = 11 := count 1
  have f : fee W (col B 7)+1 = 4 := actual_fee (s:=t.val) (by decide) (by omega) (by unfold t;rw [once];rfl) w (by decide)
  have z : fee W (col B 9)+1 = 4 := actual_fee (s:=t.val) (by decide) (by omega) (by unfold t;rw [once];rfl) w (by decide)
  have m : insert (g,i) (pieces (col B 7)) ⊆ pieces (col B 9) := by
    rw [col9,col7]
    rintro ⟨b,j⟩ y
    rw [pieces_iff (pk.down.fits _)]
    rcases Finset.mem_insert.mp y with d|u
    · rw [d];exact e
    have h := (pieces_iff ((R5Series.board Y).fits _)).mp u
    exact (pk.left_iff (Table.lt h)).mpr h
  have q : (g,i) ∉ pieces (col B 7) := fun u => a.not_gt (Table.lt ((pieces_iff (B.fits _)).mp u))
  have r := Finset.sum_le_sum_of_subset m (f:=W)
  rw [Finset.sum_insert q] at r
  have u : 0 < W (g,i) := by have := Table.lt e;rw [w (by omega : i < 11)];omega
  change W (g,i) + fee W (col B 7) ≤ fee W (col B 9) at r
  omega

theorem blank {n i j : ℕ} {g : Addr} (a : 7 ≤ i) (b : i < 9) (c : 9 ≤ j)
    (e : M (n+1) g i j) : False := no_link a (R5Series.first_link pk c b e a)

theorem costs {n j : ℕ} {W : Weight} (a : 7 ≤ j) (b : j < (M n).n)
    (w : Law (M (n+1)) W (M (n+1)).n) : fee W (col (M (n+1)) (j+2)) = fee W (col (M n) j) := by
  let s : Slide (M n) (M (n+1)) 7 2 (M n).n := R5Series.periodic pk n
  have q : Quiet (M (n+1)) 7 2 := fun ⦃_ _ _⦄ l k o p => (blank l k o p).elim
  have e : pieces (col (M (n+1)) (push 7 2 j)) = (pieces (col (M n) j)).image (Quiet.move 7 2) := by
    ext ⟨g,i⟩;rw [pieces_iff ((M _).fits _),Finset.mem_image]
    constructor
    · intro p
      have r : ∃ t, i = push 7 2 t := by
        rcases lt_or_ge i 7 with l|l
        · exact ⟨i,(push_left l).symm⟩
        have k : 9 ≤ i := by
          by_contra! z;exact blank l z (by rw [push_right a];omega) p
        exact ⟨i-2,by rw [push_right (by omega)];omega⟩
      obtain ⟨t,rfl⟩ := r
      obtain ⟨h,rfl⟩ := q.old (by decide) (loc p)
      exact ⟨(h,t),(pieces_iff ((M _).fits _)).mpr (s.reflect b p),rfl⟩
    rintro ⟨⟨h,t⟩,u,d⟩;rw [← d];exact s.carry b ((pieces_iff ((M _).fits _)).mp u)
  have u : (M n).n+2 = (M (n+1)).n := by rw [M,M,R5Series.term_n,R5Series.term_n,border,border,Nat.succ_mul];omega
  have r : Same (M n) (M (n+1)) (M n).n := by
    rw [M,R5Series.term_n,← R5Series.term_head pk n];exact take_same _ _
  rw [fee,fee,← push_right (d:=2) a,e,Finset.sum_image (Quiet.move_inj _ _).injOn]
  refine Finset.sum_congr rfl ?_
  rintro ⟨h,i⟩ p
  have t := (pieces_iff ((M _).fits _)).mp p
  exact q.invariant (by decide) s (w.same r (by omega)) w ((Table.lt t).trans b)
    (((pushMono 7 2) (Table.lt t)).trans (by rw [push_right a];omega)) (minG t)
end
end R5ZChain.HZY.Roof
