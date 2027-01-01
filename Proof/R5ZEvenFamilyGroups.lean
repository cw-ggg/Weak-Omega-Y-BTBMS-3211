import R5ZEvenFamilyRun
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace R5ZEvenFamily
open Classical R5Z R5Z.Fee R5Z.Outer R5Z.Fee.Pieces R5Z.Failure R5Z.Failure.FeeStar
open R5ZStableScanY R5ZStableEntryY
open R5Z.Fee.Pieces.Forest.Relative.Cert (bit)
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
variable {s : Expr} {n i : ℕ}

/-- 同胞叶的每一格次数为零，且实父不迟于根 3。 -/
theorem leaf_bits (b : (code s).bit = bit (grid n)) (l : 4 ≤ i) (u : i < n+4)
    {g : Addr} {j : ℕ} (m : (code s) g j i) : j ≤ 3 ∧ g.deg = 0 := by
  rw [b,Forest.Relative.Cert.bit,at_high l u] at m
  have a : ∀ p ∈ colAt 4, p.2 ≤ 3 ∧ p.1.deg = 0 := by decide +kernel
  exact a (g,j) m

theorem direct (b : (code s).bit = bit (grid n)) (l : 4 ≤ i) (u : i < n+4) :
    OY.Direct (code s) 3 i := by
  refine ⟨touch (cell_iff.mp (doubles b l u).2).bit,?_⟩
  rintro j ⟨g,m⟩
  exact (leaf_bits b l u m).1

theorem kept (b : (code s).bit = bit (grid n)) (l : 4 ≤ i) (u : i < n+4) :
    ¬ FeeStar.Skipped (code s) 3 (pricePlus (code s)) (priceStop (code s)) i := by
  have no : ∀ j h, ¬ Owner (code s) j i h := by
    intro j h t
    obtain ⟨_,_,k,pos,_⟩ := owner_iff.mp t
    exact pos.ne' (leaf_bits b l u k.paid.1).2
  rintro ⟨j,z,rfl|a,_,t⟩
  · rcases t with ⟨_,_,_,_,_,t⟩|⟨_,_,_,_,_,_,t⟩
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at t
      exact no _ _ t
    exact no _ _ t
  exact z.not_ge ((direct b l u).2 a)

theorem tags (b : (code s).bit = bit (grid n)) (r : Root s 3) (l : 4 ≤ i) (u : i < n+4) :
    Forest.rel (code s) 3 (n+4) i = some 2 ∧ Forest.absName (code s) 3 (n+4) i = some 6 := by
  obtain ⟨a,c⟩ := doubles b l u
  have k := (cell_iff.mp a).bit
  have t := (cell_iff.mp c).bit
  have h : ¬ (code s) publicRow 2 i := fun m => public_lt.not_ge ((cell_iff.mp a).high m)
  rw [Forest.rel,Forest.absName,bodyTag,bodyNumber,bodyNames,Nat.sub_add_cancel (by omega : 1 ≤ i)]
  simp only [
    if_pos (And.intro u k),if_neg h,r.trail,List.singleton_append,List.filter_cons,
    decide_eq_true k,decide_eq_true t,if_true,List.filter_nil];exact ⟨rfl,rfl⟩

theorem partition (e : s.val = original n) (b : (code s).bit = bit (grid n)) :
    Forest.Partition (code s) 3 (n+4) 4 (List.range' 4 n) := by
  suffices ∀ k i, 4 ≤ i → i+k = n+4 → Forest.Partition (code s) 3 (n+4) i (List.range' i k) from
    this n 4 le_rfl (by omega)
  intro k
  induction k with
  | zero => intro i _ h;rw [List.range'_zero,show i = n+4 by omega];exact .nil
  | succ k ih =>
    intro i l h
    have u : i < n+4 := by omega
    have a := ystop_range (s:=s) (x:=i) (by rw [len,e,length];omega)
    rw [e,(leaf_span l u).2] at a
    rw [List.range'_succ]
    exact .cons (direct b l u) a (ih (i+1) (by omega) (by omega))

theorem sites (b : (code s).bit = bit (grid n)) :
    bodySites (code s) (priceStop (code s)) 3 (n+4) = List.range' 4 n := by
  rw [bodySites,Nat.add_sub_cancel]
  apply List.filter_eq_self.mpr
  intro i m
  obtain ⟨l,u⟩ := List.mem_range'_1.mp m
  exact decide_eq_true (kept b l (by omega))
end R5ZEvenFamily
