import R5ZChainArmsLetters

/-! 只有同一标记下两条内行之间的价格次序需要外证。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open WeakE.Cover (Letter)
open R5ZChain.HZY.Cap (label)
variable {h g : Addr} {r t i j a x k : ℕ} {v w : Digits}

def rootOf : Addr → ℕ
  | .tip .sky r _ => r
  | .tip (.tip _ r _) _ _ => r
  | .sky => 0

theorem band (m : Kind h) (w : Digits) :
    (rootOf h = 0 ∨ 4 ≤ rootOf h) ∧ bare (rootOf h) 0 ≤ h ∧ h ≤ bare (rootOf h) 1 ∧
    [label (rootOf h-2)] ≤ charge h w ∧ charge h w ≤ high (rootOf h-2) := by
  rcases m with rfl|⟨b,l,rfl⟩|⟨b,l,rfl⟩|⟨b,c,l,y,rfl⟩
  · exact ⟨.inl rfl,le_rfl,(bare_mono 0 (by decide : 0 < 1)).le,le_rfl,
      (List.cons_lt_cons_self.mpr (List.nil_lt_cons _ _)).le⟩
  · exact ⟨.inr l,le_rfl,(bare_mono b (by decide : 0 < 1)).le,le_rfl,
      (List.cons_lt_cons_self.mpr (List.nil_lt_cons _ _)).le⟩
  · exact ⟨.inr l,(bare_mono b (by decide : 0 < 1)).le,le_rfl,
      (List.cons_lt_cons_self.mpr (List.nil_lt_cons _ _)).le,le_rfl⟩
  have e : bare b 0 < branchAt b c := Addr.lt_tip (by exact ⟨trivial,Nat.zero_le _,trivial⟩)
    y (bare_mono b (by decide : 0 < 1)) 0
  exact ⟨.inr l,e.le,(Addr.tip_lt ..).le,(List.cons_lt_cons_self.mpr w.positive).le,
    (List.cons_lt_cons_self.mpr (w.lt l)).le⟩

theorem grouped (m : Kind h) (e : rootOf h = r) : h = bare r 0 ∨ h = bare r 1 ∨
    ∃ t, 4 ≤ r ∧ h = branchAt r t := by
  subst r;rcases m with rfl|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,t,l,_,rfl⟩
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr ⟨t,l,rfl⟩)

def NeedLT (g h : Addr) (v w : Digits) :=
  ∀ r i j, g = branchAt r i → h = branchAt r j → v.val < w.val

theorem charge_lt (m : Kind g) (n : Kind h) (l : g < h) (z : NeedLT g h v w) : charge g v < charge h w := by
  obtain ⟨_,a,b,_,c⟩ := band m v
  obtain ⟨e,d,f,y,_⟩ := band n w
  rcases lt_trichotomy (rootOf g) (rootOf h) with r|r|r
  · exact lt_of_le_of_lt c (lt_of_lt_of_le (List.cons_lt_cons_iff.mpr (.inl (label_lt.mpr (by omega)))) y)
  · rw [r] at a b
    rcases grouped m r with rfl|p|⟨i,k,rfl⟩
    · rcases grouped n rfl with q|q|⟨j,_,q⟩
      · exact (l.ne q.symm).elim
      · exact (show charge h w = high (rootOf h-2) from by nth_rw 1 [q];rfl) ▸
          List.cons_lt_cons_self.mpr (List.nil_lt_cons _ _)
      have u : charge h w = label (rootOf h-2) :: w.val := by nth_rw 1 [q];rfl
      rw [u];exact List.cons_lt_cons_self.mpr w.positive
    · exact l.not_ge (f.trans_eq p.symm) |>.elim
    rcases grouped n rfl with q|q|⟨j,_,q⟩
    · exact (l.not_ge (q.le.trans a)).elim
    · have u : charge h w = high (rootOf h-2) := by nth_rw 1 [q];rfl
      rw [u];exact List.cons_lt_cons_self.mpr (v.lt k)
    have u : charge h w = label (rootOf h-2) :: w.val := by nth_rw 1 [q];rfl
    rw [u];exact List.cons_lt_cons_self.mpr (z _ i j rfl q)
  exact (l.not_ge (f.trans ((Addr.tip_left .sky r 1 0).le.trans a))).elim
end R5ZChainArms
