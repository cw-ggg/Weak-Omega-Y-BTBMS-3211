import R5WMixedKeys

/-! Decode the comparison on all pairs, including distinct origins.
The two remaining row laws are explicit inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5WMixed
open R5WCode R5WInternal R5WBlocks R5WPool R5WBranches OneY.PairPTO.ACA Classical
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WSeed R5WDescent R4Forest
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U K L : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {m : Nat} {D : Decoder m} {d : Num V → Num V} {u : Num V → Old V}
  [LinearOrder K] {k : Old V → K} {z j : Num V}
  [LinearOrder L] {key : Old V → L} {p : Ranking H}

omit [LinearOrder K] [LinearOrder L] in
theorem classify (H : HeadData V) (s : Source R D d) (a : InPool R d z) (l : j < count R z) :
    (Shut R (atSite R z j) ∧ exit R H (child R H z j) = none ∧ InPool R d (index R z j)) ∨
    (¬Shut R (atSite R z j) ∧ exit R H (child R H z j) = some (numeral H z)) := by
  have v := direct R l
  have r := s.atRoot R a
  obtain ⟨o,e,h,_⟩ := r.move _ v.2.1
  have c : Shut R (atSite R z j) ↔ Closed R (R5WBranches.word R z) (pos R z j) := by
    simp only [Shut,atSite,index,e,site,layer,R.left_pair,R.right_pair]
  rcases result R H s a v with ⟨q,t⟩|⟨q,_,t⟩
  · obtain ⟨i,f,_⟩ := a
    exact .inl ⟨c.mpr t,q,i,o.trans f,h t⟩
  have no := ((replies R s a v).resolve_left fun x => x.2 _ t).1
  exact .inr ⟨mt c.mp no,q⟩

omit [LinearOrder K] [LinearOrder L] in
theorem flag_eq (H : HeadData V) (x i : Num V) :
    flag R H (child R H x i) = decide (¬Bare R (atSite R x i)) := by
  rw [flag,R5WBranches.child,read_num,Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff];rfl

theorem decode (s : Source R D d) (a : Compares H R D d key) (b : Orders R H D d k)
    (u : Num V → Old V) (p : Ranking H) (x y : Num V) (hx : InPool R d x) (hy : InPool R d y)
    (i j : Num V) (hi : i < count R x) (hj : j < count R y) :
    lt D R (R.pair (atSite R x i) (atSite R y j)) ↔
      childKey (pool R d H key p) (fibre R H u k p) (exit R H) (flag R H) (child R H x i) <
      childKey (pool R d H key p) (fibre R H u k p) (exit R H) (flag R H) (child R H y j) := by
  rw [lt_pair]
  rcases classify R H s hx hi with ⟨cx,ex,px⟩|⟨cx,ex⟩ <;>
    rcases classify R H s hy hj with ⟨cy,ey,py⟩|⟨cy,ey⟩
  · simp only [Mixed,cx,cy,not_true,false_or,true_and,false_and,or_false,childKey,ex,ey]
    simpa [pool,atSite,index,R5WBranches.child,numeral] using (a _ _ px py).symm
  · simp [Mixed,cx,cy,childKey,ex,ey]
  · simp [Mixed,cx,cy,childKey,ex,ey]
  have t : k (child R H x i) < k (child R H y j) ↔ Before R D (atSite R x i) (atSite R y j) :=
    b _ _ (located R s hx (direct R hi).2.1) (located R s hy (direct R hj).2.1)
  by_cases f : Bare R (atSite R x i) <;> by_cases g : Bare R (atSite R y j) <;>
    simp [Mixed,cx,cy,childKey,ex,ey,flag_eq,Prod.Lex.lt_iff,f,g,fibre,issue,t]

/-- These are exactly the two row laws, with the program fixed. -/
structure RowLaws (D : Decoder m) (d : Num V → Num V) : Prop where
  weak : ∀ x, InPool R d x → ∀ i j, i ≤ j → j < count R x →
    ¬lt D R (R.pair (atSite R x i) (atSite R x j))
  split : ∀ x y, InPool R d x → InPool R d y → CleanLT R D (loc R x) (loc R y) →
    ∃ i, i < count R y ∧ (∀ j < i, j < count R x ∧
      ¬lt D R (R.pair (atSite R x j) (atSite R y j)) ∧ ¬lt D R (R.pair (atSite R y j) (atSite R x j))) ∧
    (i < count R x → lt D R (R.pair (atSite R x i) (atSite R y i)))

def comparison (s : Source R D d) (a : Compares H R D d key) (b : Orders R H D d k)
    (u : Num V → Old V) (p : Ranking H) (law : RowLaws R D d) :
    Comparison R D H d (pool R d H key p) (fibre R H u k p) :=
  ⟨lt D,lt_pr D,decode R s a b u p,law.weak,law.split⟩
end
end R5WMixed
