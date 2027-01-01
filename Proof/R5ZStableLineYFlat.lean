import R5ZStableLineYWrite
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZStableLineY
open R5Z R5Z.Outer R5Z.OY R5Z.Fee R5Z.Failure R5ZStableScanY
open R5Z.Letter.SupportY R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZStableEntryY
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {x i j d : ℕ}

structure Flat (s : Expr) : Prop where
  input : Input s
  lower : ∀ i, 2 < i → i < len s → 7 < num s.val i
  desc : ∀ i j, 2 < i → i < j → j < len s → num s.val j ≤ num s.val i

theorem Flat.root (f : Flat s) (a : 2 < x) (b : x < len s) : Root s x := by
  apply R5ZStableEntryY.root f.input _ (f.lower _ a b)
  exact ⟨touch (R5ZTreeY.linked f.input a b),fun ⦃k⦄ v => le_of_not_gt fun t =>
    (larger v).not_ge (f.desc _ _ t v.left b)⟩

theorem Flat.records (f : Flat s) (a : 2 < x) (b : x < len s) :
    Outer.records (code s) x = [Outer.entry 2 (level (num s.val x - 8))] := by
  obtain ⟨d,e,_,_,h,_⟩ := (f.root a b).peak
  rw [←symbol_eq,h,e,Nat.add_sub_cancel]

theorem Flat.below (f : Flat s) (a : 2 < i) (b : i < j) (k : j < len s) (p d : ℕ) :
    Outer.records (code s) j ≤ (Outer.records (code s) i).map (moved p d) := by
  rw [f.records (a.trans b) k,f.records a (b.trans k),List.map_singleton]
  have l := level_mono.monotone (Nat.sub_le_sub_right (f.desc _ _ a b k) 8)
  have t := l.trans (Failure.raised _ p d)
  have u : 2 ≤ OneY.Normalization.push p d 2 := by unfold OneY.Normalization.push;split <;> omega
  rcases u.eq_or_lt with e|e
  · rcases t.eq_or_lt with q|q
    · exact le_of_eq (congrArg (fun a : Item => [a]) (ofLex.injective (Prod.ext e q)))
    exact le_of_lt (List.cons_lt_cons_iff.mpr (.inl (Prod.Lex.lt_iff.mpr (.inr ⟨e,q⟩))))
  exact le_of_lt (List.cons_lt_cons_iff.mpr (.inl (Prod.Lex.lt_iff.mpr (.inl e))))

/-- 全部可比位置逐个不增，第二个后缀还真短。 -/
theorem Flat.tails (f : Flat s) (p d : ℕ) {n m : ℕ} (a : 2 < i) (b : i < j)
    (l : n < m) (k : j+n ≤ len s) :
    (List.range' j n).map (Outer.records (code s)) <
      ((List.range' i m).map (Outer.records (code s))).map (List.map (moved p d)) := by
  induction n generalizing i j m with
  | zero =>
    cases m with
    | zero => omega
    | succ => simp only [List.range'_zero,List.range'_succ,List.map_nil,List.map_cons];exact List.nil_lt_cons _ _
  | succ n ih =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [List.range'_succ,List.range'_succ,List.map_cons,List.map_cons,List.map_cons,List.cons_lt_cons_iff]
    rcases (f.below a b (by omega) p d).eq_or_lt with e|e
    · exact .inr ⟨e,ih (by omega) (by omega) (by omega) (by omega)⟩
    exact .inl e

theorem Flat.inside (f : Flat s) : Local (code s) 2 := by
  intro p d j h u
  obtain ⟨r,t⟩ := over_root u
  apply (Outer.anchor (code_order _) r u.width t).mpr _ j u
  rw [forecast,after,after,code_n]
  rw [code_n] at t
  have v := u.width
  apply f.tails <;> omega

theorem Flat.stop (f : Flat s) (a : 2 < x) (b : x < len s) : ystop s.val x = x+1 := by
  have k := f.root a b
  have h := k.bounds
  by_contra e
  have v := (k.span.span (x+1)).mpr ⟨by omega,by omega⟩
  exact (larger v).not_ge (f.desc _ _ a (by omega) (by omega))
end R5ZStableLineY
