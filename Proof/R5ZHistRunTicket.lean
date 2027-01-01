import R5ZHistRunMinimum
/-! 首遇末槽的抬价不会越过先前同父实价。先前闭合内件正好是上取的比较对象。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x z p q w : ℕ} {A P R : Stack} {l a b c : Column} {H K J G V : Forest}

theorem before_fee (h : Noninc (tokens (priceRow z (l ++ (q,H)::c)))) {d : ℕ} (m : (d,V) ∈ l) :
    q < d ∨ q = d ∧ H ≤ V := by
  rw [priceRow,List.map_append,tokens_append,Noninc,List.pairwise_append] at h
  have a : toLex (d,relKey z V) ∈ tokens (priceRow z l) := List.mem_map.mpr
    ⟨_,List.mem_map.mpr ⟨(d,V),m,rfl⟩,rfl⟩
  have y := Prod.Lex.le_iff.mp (h.2.2 _ a (toLex (q,relKey z H)) List.mem_cons_self)
  rcases y with y|⟨g,t⟩
  · exact .inl y
  exact .inr ⟨g,le_of_not_gt fun k => t.not_gt ((relKey_lt_iff _ _ _).mpr k)⟩

theorem end_sorted (z : ℕ) (n : Noninc (tokens (priceRow z l)))
    (u : ∀ d V, (d,V) ∈ l → p < d ∨ p = d ∧ K ≤ V) :
    Noninc (tokens (priceRow z (l ++ [(p,K)]))) := by
  rw [priceRow,List.map_append,tokens_append]
  refine List.pairwise_append.mpr ⟨n,by exact List.pairwise_singleton _ _,?_⟩
  intro a y b m
  obtain ⟨v,g,rfl⟩ := List.mem_map.mp y
  obtain ⟨⟨d,V⟩,h,rfl⟩ := List.mem_map.mp g
  obtain rfl := (show b = toLex (p,relKey z K) from List.mem_singleton.mp m)
  apply Prod.Lex.le_iff.mpr
  exact (u _ _ h).imp_right fun k => ⟨k.1,le_of_not_gt fun t => k.2.not_gt ((relKey_lt_iff _ _ _).mp t)⟩

theorem last_line (lo : w < A.length) (k : Last w l p J q H c R)
    (old : Line (A.length+1) (move w 1 l ++ (q,H)::c))
    (s : Slots A (l ++ [(p,K)])) (f : Finish (A ++ [l ++ [(p,K)]]) J K)
    (inner : Fit (A.length+1) K) : Line A.length (l ++ [(p,K)]) := by
  have prep {d : ℕ} {V : Forest} (m : (d,V) ∈ l) :
      (shiftVal w 1 d,shift w 1 V) ∈ move w 1 l := by
    rw [move,mapCol_eq_map];exact List.mem_map.mpr ⟨_,m,rfl⟩
  have src : q = w ∧ p = w ∧ J = Tree.empty ∨ q = shiftVal w 1 p ∧ project w H = J := by
    cases k with
    | found _ t => exact t.imp_right fun h => ⟨h.1,h.2.project⟩
    | whole e u _ _ => rw [u];exact .inr ⟨e,project_shift _ _⟩
  refine ⟨by simp,?_,end_sorted _ ?_ ?_,?_⟩
  · rintro ⟨d,V⟩ m
    rcases List.mem_append.mp m with y|y
    · have t : shiftVal w 1 d < A.length+1 := old.ear _ (List.mem_append.mpr (.inl (prep y)))
      change d < _;rw [shiftVal] at t;split at t <;> omega
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp y)
    have r : q < A.length+1 := old.ear _ (by simp : (q,H) ∈ _)
    change d < _
    rcases src with ⟨_,u,_⟩|⟨e,_⟩
    · omega
    rw [e,shiftVal] at r;split at r <;> omega
  · have g := old.ord
    rw [priceRow,List.map_append,tokens_append,Noninc,List.pairwise_append] at g
    apply (sorted_shift w 1 _).mp
    rw [← show priceRow (A.length+1) (move w 1 l) = moved w 1 (priceRow A.length l) from moved_inner 1 lo.le l]
    exact g.1
  · intro d V m
    have z := before_fee old.ord (prep m)
    rcases src with ⟨rfl,rfl,rfl⟩|⟨rfl,e⟩
    · have off : K = Tree.empty := f.elim id (fun y => Protect.close_same y .empty)
      have y : p ≤ shiftVal p 1 d := z.elim le_of_lt (fun h => h.1.le)
      rw [shiftVal] at y
      rw [off];rcases lt_or_ge p d with a|a
      · exact .inl a
      exact .inr ⟨by split at y <;> omega,empty_le_D3 _⟩
    rcases z with z|⟨eq,t⟩
    · exact .inl ((ker_shiftVal_strictMono w 1).lt_iff_lt.mp z)
    have g := (project_le w H V).mpr t
    rw [e] at g
    exact .inr ⟨(ker_shiftVal_strictMono w 1).injective eq,
      f.elim (fun y => y.le.trans g) (fun y => y.le (Agree.refl _) (s (d,V) (by simp [m])) g)⟩
  rintro ⟨d,V⟩ m
  rcases List.mem_append.mp m with y|y
  · exact (fit_shift (d := 1) (w := w) (z := A.length+1) (by omega)).mp
      (old.inner _ (List.mem_append.mpr (.inl (prep y))))
  rw [List.mem_singleton.mp y];exact inner

end R5Z.HistRun
