import R5ZSelfReadYRows
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZSelfReadY
open OmegaY.Normalization.Scale
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.Fee R5Z.OY R5Z.Failure R5Z.Failure.FeeStar R5ZZoneYRun
open R5ZYLiftPosition (extra stem)
open R5Z.Fee.Pieces.Forest.Relative.Cert (bit)
variable {s : Expr}

theorem table_eq (e : s.val = fullHead w) : (code s).bit = bit grid := by
  obtain ⟨u,a,b,_⟩ := checked
  rwa [show s = u from Subtype.ext (e.trans a.symm)]

theorem payments (e : s.val = fullHead w) (i : ℕ) : rows (code s) i = R5ZFullReadY.emit (grid i) := by
  symm;apply R5ZFullReadY.emit_eq;intro h j;rw [table_eq e];rfl

/-- 直接从原生次行实父求名链。 -/
theorem native_paths (e : s.val = fullHead w) :
    pathOf (code s) 3 = [2] ∧ pathOf (code s) 4 = [2,3] ∧
    pathOf (code s) 5 = [2,3] ∧ pathOf (code s) 6 = [2,3,5] := by
  have an := Fee.relative (s:=s) (by rw [e];rfl)
  have link (i j : ℕ) (h : (publicRow,2) ∈ grid i)
      (v : (secondRow,j) ∈ R5ZFullReadY.emit (grid i)) :
      pathOf (code s) i = pathOf (code s) j ++ [j] := by
    rw [←payments e] at v
    exact (an.chain (code_order _) (x:=i) (by rw [table_eq e];exact h) (mem_rows.mp v)).2
  have c := link 3 2 (by decide +kernel) (by decide +kernel)
  have d := link 4 3 (by decide +kernel) (by decide +kernel)
  have f := link 5 3 (by decide +kernel) (by decide +kernel)
  have g := link 6 5 (by decide +kernel) (by decide +kernel)
  simp only [g,f,d,c,path_root];exact ⟨rfl,rfl,rfl,rfl⟩

theorem native_issue (e : s.val = fullHead w) :
    Fee.main (code s) 4 (stem 3) = some (extra 3) ∧ ¬ Continued (code s) 4 (extra 3) ∧
    Fee.cover (code s) 3 4 = some 4 ∧ Fee.cover (code s) 3 5 = some 4 ∧
    Fee.cover (code s) 3 6 = some 4 ∧ Inside (code s) 4 6 := by
  have p : Pays (col (code s) 4) (extra 3) 3 := by
    apply (mem_rows (a:=(extra 3,3))).mp;rw [payments e];decide +kernel
  have m : ∀ a ∈ grid 4, a.1 ≤ extra 3 := by decide +kernel
  have high {i g} (v : (code s) g i 4) : g ≤ extra 3 := by
    rw [table_eq e] at v;exact m (g,i) v
  have q : Direct (code s) 3 4 := ⟨⟨_,p.1⟩,fun ⦃_⦄ ⟨_,u⟩ => Nat.le_of_lt_succ (Table.lt u)⟩
  have a : (code s).BelowCol 4 5 := ⟨ground,by rw [table_eq e];change (ground,4) ∈ grid 5;decide +kernel⟩
  have b : (code s).BelowCol 5 6 := ⟨ground,by rw [table_eq e];change (ground,5) ∈ grid 6;decide +kernel⟩
  have c := a.trans b
  exact ⟨main_some.mpr ⟨⟨p,by decide,rfl⟩,fun _ v => high v.1.1⟩,
    fun ⟨_,_,l,v⟩ => l.not_ge (high v),cover_some.mpr ⟨q,.inl rfl⟩,
    cover_some.mpr ⟨q,.inr a⟩,cover_some.mpr ⟨q,.inr c⟩,.inr c⟩

/-- 第 5 列的末次低位仍在发出者底树内，第 6 列的非末低位沿用同一次发行。
    任意价表均有此同源性，不需假设上限、排序或数值。 -/
theorem native_charge {α : Type} [LinearOrder α] [OrderBot α] (M : Fee.Sheet α)
    (e : s.val = fullHead w) :
    M.nominal (code s) 4 3 (stem 3) = M.issue (code s) 4 (stem 3) ∧
    M.settleLow (code s) 5 (stem 3) = M.issue (code s) 4 (stem 3) ∧
    M.nominal (code s) 6 5 (stem 3) = M.issue (code s) 4 (stem 3) := by
  obtain ⟨_,_,a,b,c,v⟩ := native_issue e
  have h : (stem 3).q = 3 := rfl
  have d : (stem 3).deg = 0 := rfl
  have t : Inside (code s) 4 (5+1) := v
  simp [Fee.Sheet.nominal,Fee.Sheet.old,Fee.Sheet.settleLow,h,d,a,b,c,t]
end R5ZSelfReadY
