import R5ZChainMirror
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

namespace Leaf
open OneY.Normalization (push)
variable {d k : ℕ}

theorem seam_link (d n : ℕ) : panel d n G (cap n-1) (cap n) := by
  have l : 7+n*3 < 8+n*3 := by omega
  obtain ⟨g,t⟩ := cover_adjacent d n (7+n*3) (by omega) l
  have a := adjacent d n (6+n*3) (by omega) (by rw [tilesAt,R5Series.term_n,border];omega)
  rw [show 6+n*3+1 = 7+n*3 by omega] at a
  have p := Table.lower t (dest ((cover_prefix d n l).mpr a)) (minG t)
  have q := (slide d n).carry (by unfold site;omega : 7+n*3+1 < site n) p
  rw [push_right (by omega : 4 ≤ 7+n*3),push_right (by omega : 4 ≤ 7+n*3+1),
    show 7+n*3+(site n-4) = cap n-1 by unfold cap site;omega,
    show 7+n*3+1+(site n-4) = cap n by unfold cap site;omega] at q;exact q

theorem local_fee (o : A.Ordered) (w : Law A W n) (u : x < n) (a : A.Peak j h x)
    (b : ∀ ⦃g i⦄, A g i j → x < i → g = G) (v : G ≤ h) (g0 : Loc A x G) (p : j < n) :
    W (G,j) + fee W (col A x) = fee W (clip A x h h) := by
  have z := clip_ready o (loc a.bit) le_rfl
  have y : (pieces (col A j)).filter (fun q => G < q.1) =
      (pieces (clip A x h h)).filter (fun q => G < q.1) := by
    ext ⟨g,i⟩
    rw [Finset.mem_filter,Finset.mem_filter,pieces_iff (A.fits _),pieces_iff z.1]
    apply and_congr_left;intro l
    rcases lt_trichotomy i x with t|rfl|t
    · rw [clip_old t];exact ⟨fun q => ⟨(Table.branch a.bit t (a.high q).1).mp q,(a.high q).1⟩,
        fun q => Table.trans q.1 a.bit q.2⟩
    · rw [clip_at];exact ⟨fun q => ⟨loc q,(a.high q).1⟩,fun q => Table.lower a.bit q.1 q.2⟩
    exact iff_of_false (fun q => l.ne' (b q t)) (fun q => t.not_ge (Nat.le_of_lt_succ (z.1.shape q).2))
  have e : (pieces (clip A x h h)).filter (fun q => q.1 ≤ G) = pieces (clip A x G G) := by
    ext ⟨g,i⟩;rw [Finset.mem_filter,pieces_iff z.1,pieces_iff (clip_ready o g0 le_rfl).1]
    · constructor
      · rintro ⟨(⟨q,_⟩|⟨rfl,q,_⟩),l⟩
        · exact .inl ⟨q,l⟩
        exact .inr ⟨rfl,q,l⟩
      rintro (⟨q,l⟩|⟨rfl,q,l⟩)
      · exact ⟨.inl ⟨q,l.trans v⟩,l⟩
      exact ⟨.inr ⟨rfl,q,l.trans v⟩,l⟩

  have l := split_fee w u G
  have g := (clip_G (W:=W) o g0 le_rfl).trans l;unfold fee at g
  conv => rhs;unfold fee
  rw [w p,y,← Finset.sum_filter_add_sum_filter_not (pieces (clip A x h h)) (fun q => q.1 ≤ G) W,e]
  simp only [not_le];rw [g];unfold fee;omega
end Leaf
end
end R5ZChain
