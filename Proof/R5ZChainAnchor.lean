import R5ZChainLow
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
variable {d k : ℕ}

theorem lower_ready (o : A.Ordered) (b : 5 ≤ x) (v : A (hi d) 4 5)
    (a : k ≤ d+1) (u : ∀ i, 5 ≤ i → i < x → ∃ h, A h i (i+1)) :
    Ready A (x+1) (clip A 4 (bare 4 k) (bare 4 k)) := by
  have w := clip_ready o (show Loc A 4 (bare 4 k) from Loc.head _ _ _) le_rfl
  refine ⟨⟨fun ⦃_ _⦄ p => ⟨(w.1.shape p).1,by have := (w.1.shape p).2;omega⟩,
    w.1.branch,w.1.lower,w.1.finite,w.1.localOrder⟩,?_⟩
  intro j l
  rcases lt_trichotomy j 5 with f|rfl|f
  · exact w.2 _ f
  · rintro i g _ (⟨p,t⟩|⟨rfl,p,t⟩) y
    · exact (y (Table.trans p v (t.trans ((bare_mono _).monotone a)))).elim
    exact (y (Table.lower v p (t.trans ((bare_mono _).monotone a)))).elim
  obtain ⟨h,t⟩ := u (j-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at t
  intro i g _ p _
  have := (w.1.shape p).2
  exact ⟨j-1,h,by omega,by omega,t,fun q => (by have := (w.1.shape q).2;omega)⟩

theorem head_eq {s : Expr} (p : s.val = bridgeWord d n (k+4)) :
    Same (code s) (cover d n) (8+n*3+1) := by
  have e : (sequence d n ++ [endVal d n+2]).length = 8+n*3+1 := by
    rw [List.length_append,← formula];exact congrArg (·+1) (width d n)
  rw [← e];apply code_front (tail:=[k+4]) (tail':=[d+5])
  · rw [p,bridgeWord,List.append_assoc];rfl
  rw [bridge_eq,bridgeWord,List.append_assoc];rfl

theorem anchor {s : Expr} (p : s.val = bridgeWord d n (k+4)) (a : k ≤ d+1) :
    col (code s) (8+n*3+1) = clip (code s) 4 (bare 4 k) (bare 4 k) := by
  obtain ⟨W,w⟩ := supply (code s) (8+n*3+2)
  have u := head_eq p
  have e : Same (code s) (T d) 8 := (((u.restrict (by omega)).trans (cover_prefix d n)).restrict
    (by omega)).trans (R5Series.term_pre _ _)
  have l : (sequence d n).length = 8+n*3 := by rw [← formula];exact width d n
  have b : Anchor (code s) 4 := fun ⦃_ _⦄ t => mid d ((e (by decide : 4 < 8)).mp t)
  have link := (e (by decide : 4 < 8)).mpr (base d).bit
  have q : fee W (col (code s) 4) + 1 = 2 := by
    rw [e.colEq (by decide : 4 < 8)]
    exact actual_fee (by decide) (by change 4 < 9;decide) rfl (w.same e.symm (by omega)) (by decide)
  apply digit (v:=k+4) (by omega) (by rw [len,p,bridgeWord,List.length_append,l];simp) _ w (by omega)
    (lower_ready (code_order _) (by omega) ((e (by decide : 5 < 8)).mpr (fifth d).edge) a ?_)
  · rw [b.single (fun _ => link) (code_order _) w (by omega),show shell 4 = 1 by rfl];omega
  · rw [p,bridgeWord,← l,List.getElem?_append_right (Nat.le_succ _),show (sequence d n).length.succ - (sequence d n).length = 1 by omega];rfl
  intro i r m;obtain ⟨h,z⟩ := cover_adjacent d n i r m
  exact ⟨_,(u (by omega : i+1 < 8+n*3+1)).mpr z⟩
end Leaf
end
end R5ZChain
