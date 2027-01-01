import R5ZFeeActiveBare
/-! 对任意整词后缀，原表的全字与压名出口同时成立。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest.Active
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n : ℕ} {h g H : Addr} {T : Symbol}
variable {y z L X : ℕ}
open OY.Projection OY.Physical
variable {γ β ν : Type} [LinearOrder γ] [LinearOrder β]
  [LinearOrder ν] {R : Receipts (Packet γ β ν)} {σ : ℕ → ℕ}

theorem simple_decode (s : Anchors A) (o : A.Ordered) (b : Flat A x) (l : y ≤ x)
    (t : Plain R A y) (v : publicAt A y) (stop : ℕ → ℕ)
    (u : ∀ ⦃i⦄, i ∈ pathOf A y → σ ((pathOf A y).idxOf i) = i) :
    (rankedFees R A stop y).map (rankSlot σ) = published R A stop secondRow y := by
  rw [rankedFees,b.public l,aboveBare,t.over_rows]
  apply rendered_back _ _ u
  · intro a z
    obtain ⟨c,k,rfl⟩ := List.mem_map.mp z
    obtain ⟨m,h⟩ := List.mem_filter.mp k
    have p := (mem_rows.mp m).1
    have g : secondRow < c.1 := of_decide_eq_true h
    exact ⟨Table.lt p,(s.supplied o (v.resolve_left ((s.at_public o p g).2.trans_lt (Table.lt p)).ne') p g).2⟩
  intro a z i w
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp z
  obtain ⟨_,e,_⟩ := w
  exact (List.not_mem_nil e).elim

theorem actual_rank (o : A.Ordered) (s : Anchors A) (f : First A q d j) (v : publicAt A q)
    (a : A h q (q+d)) (l : secondRow < h) (R : Receipts (Packet γ β ν)) (stop : ℕ → ℕ) :
    RankedHigh R A stop q d := by
  have b : Flat A (q+d) := fun ⦃_ _ _⦄ k t => pre_zero o s f (k.trans_lt (f.within o).1) t
  have t := high_exit s o f b v a l R stop
  have z := s.active o v a l
  have m := (s.supplied o z a l).2
  have no : ∀ ⦃m H⦄, LastPaid A q m H → 0 < H.deg → False :=
    fun ⦃_ _⦄ h z => z.ne (b (Table.lt a).le h.paid.1).symm
  refine ⟨⟨simple_exit o b f a R,t,fun ⦃_ _⦄ p h => (no p h).elim⟩,?_,fun ⦃_ _⦄ p h => (no p h).elim⟩
  exact byRank_exit t (unrank_strict A (q+d)) (unrank_pos m)
    (simple_decode s o b (Table.lt a).le (b.plain R (Table.lt a)) v stop (fun ⦃_⦄ => unrank_prior m))
    (simple_decode s o b le_rfl (right_plain o f b a R) (.inr z) stop (fun ⦃_⦄ => unrank_index))
end
end R5Z.Fee.Pieces.Forest.Active
