import R5ZBareScheduleLimit
/-! 以旧端点所占的同一列代替任一较小端点。初宽不变。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZBareSchedule
open R5ZBareClock Ordinal
open R5PointAnchor (child Live code)
open R5WReselectReview (Cut)
noncomputable section
attribute [local instance] wo
variable {i g : domain} {x y : Cut} {n m : ℕ}
local notation "ρ" => R5TriProbe.R

theorem restrict (a : Insert g m) (l : lt i g) : Nonempty (Insert i m) := by
  let swap (p : ℕ → ℕ) (j : ℕ) := if j = i.val then p g.val else p j
  have keep (p) {j : domain} (h : lt j i) : swap p j.val = p j.val :=
    if_neg (fun e => irrefl _ (show lt i i from (show j = i from Subtype.ext e) ▸ h))
  have new (p) : swap p i.val = p g.val := if_pos rfl
  let ok := fun k w D q => ∃ p, a.ok k w D p ∧ q = swap p
  obtain ⟨p,t⟩ := a.empty
  refine ⟨⟨ok,⟨_,p,t,rfl⟩,?_,?_,?_⟩⟩
  · rintro k w D q ⟨p,h,rfl⟩ j (rfl|⟨jk,ji⟩)
    · rw [new];exact a.slot h _ (.inl rfl)
    rw [keep p ji];exact a.slot h _ (.inr ⟨jk,_root_.trans ji l⟩)
  · rintro k w D q ⟨p,h,rfl⟩ j z jk (rfl|⟨zk,zi⟩) jz
    · rw [keep p jz,new];exact a.pair h j g jk (.inl rfl) (_root_.trans jz l)
    rw [keep p (_root_.trans jz zi),keep p zi]
    exact a.pair h j z jk (.inr ⟨zk,_root_.trans zi l⟩) jz
  rintro k w D q ⟨p,h,rfl⟩ _
  obtain ⟨v,F,r,e,b,d,u⟩ := a.more h trivial
  refine ⟨v,F,_,e,b,⟨r,d,rfl⟩,?_⟩
  rintro j (rfl|⟨jk,ji⟩)
  · rw [new,new];exact u g (.inl rfl)
  rw [keep r ji,keep p ji];exact u j (.inr ⟨jk,_root_.trans ji l⟩)

theorem Fits.earlier (a : Fits x m) (h : ρ y < ρ x) : Fits y m := by
  obtain ⟨g,rfl,⟨t⟩⟩ := a
  have l := h.trans (out_lt g)
  exact ⟨mark y l,mark_eq _ _,restrict t ((order_iff _ _).mpr (.inl (by rw [mark_eq];exact h)))⟩

theorem pass_down (a : Pass n m) {j : ℕ} (l : j ≤ n) : Pass j m := by
  rcases l.eq_or_lt with rfl|l
  · exact a
  obtain ⟨t⟩ := exact_test.mpr a
  exact exact_test.mp (restrict t ((typein_lt_typein _).mp (gate_mono l)))

theorem same_width (a : Fits x m) (nz : code x ≠ .nil) (k : ℕ) : Fits (child x k) m :=
  a.earlier (R5PointAnchor.smaller nz k)

theorem mark_fit (h : ρ x < ρ (R5ZFullPairRank.dst 0 false)) :
    Fits x m ↔ Nonempty (Insert (mark x h) m) := by
  refine ⟨?_,fun p => ⟨_,mark_eq x h,p⟩⟩
  rintro ⟨g,rfl,⟨t⟩⟩
  rcases trichotomous_of lt (mark (out g) h) g with a|a|a
  · exact restrict t a
  · rw [a];exact ⟨t⟩
  exact ((lt_irrefl _) ((mark_cut _ _ _).mp a)).elim

theorem gate_fit (n m : ℕ) : Fits (R5ZHZYBare.A (n+1)) m ↔ Pass n m :=
  (mark_fit (R5PointAnchor.smaller (R5ZFullPairRank.live 0 false).ne _)).trans exact_test

/-- 按真实开段的共尾性合并各孩子。无须父点为 ε 点。 -/
theorem uniform (a : ∀ k, Fits (child x k) m) (live : Live (code x)) : Fits x (m+4) := by
  have b : ρ x ≤ clock (m+1) := by
    rw [R5PointAnchor.rank_limit live]
    exact Ordinal.iSup_le (fun k => (a k).bound)
  have t : ρ x < ρ (R5ZFullPairRank.dst 0 false) :=
    (b.trans_lt (clock_lt _)).trans_le (R5ZHZYMountain.Joint.pair false)
  apply (mark_fit t).mpr
  apply insertions (m:=m+2)
  apply lt_of_le_of_lt _ (strict (Nat.lt_succ_self (m+1)))
  apply le_of_forall_lt
  intro o l
  obtain ⟨i,rfl⟩ := typein_surj lt (l.trans (typein_lt_type _ _))
  have h := (mark_cut i x t).mp ((typein_lt_typein _).mp l)
  rw [R5PointAnchor.rank_limit live,Ordinal.lt_iSup_iff] at h
  obtain ⟨k,l⟩ := h
  obtain ⟨j,d,⟨p⟩⟩ := a k
  rw [←d] at l
  exact ((typein_lt_typein _).mpr ((order_iff i j).mpr (.inl l))).trans_le p.cost
end
end R5ZBareSchedule
