import R5WBranchesRows

/-! Assemble the initial rows. The outstanding comparisons concern raw
child block order and its decomposition, not the closed-pool payment. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WBranches
open R5WCode R5WInternal R5WBlocks R5WPool OneY.PairPTO.ACA Classical
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WSeed R5WDescent R4Forest
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U K L S : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {m : Nat} {D : Decoder m} {d : Num V → Num V} {u : Num V → Old V}
  [LinearOrder K] [LinearOrder L] {key : Old V → L} {p : Ranking H} {F : Fibre H K S}

/-- Same-layer part of the zero request. The reply, not the first parent,
controls the admission. Other heights may also be enrolled. -/
def Ticket (H : HeadData V) (u : Num V → Old V) (x : Old V) :=
  ∃ n z j, u n = numeral H z ∧ col R z < j ∧ j < len R (word R z) ∧
    Reply R (get R (word R z) j) (number R (loc R z)) ∧ x = numeral H (replace R z j)

def Posts (u : Num V → Old V) (F : Fibre H K S) :=
  ∀ x, Ticket R H u x → F.member x ∧ F.name x = ↑(zero H)

def issue (H : HeadData V) (u : Num V → Old V) (more : Old V → Prop)
    (key : Old V → K) (size : Old V → S) : Fibre H K S :=
  ⟨fun x => Ticket R H u x ∨ more x,fun _ => ↑(zero H),key,size⟩

omit [LinearOrder K] in
theorem issue_posts (more : Old V → Prop) (key : Old V → K) (size : Old V → S) :
    Posts R u (issue R H u more key size) := fun _ t => ⟨.inl t,rfl⟩

abbrev addr (H : HeadData V) (u : Num V → Old V) (n : Num V) := read R H (u n)

abbrev index (z j : Num V) := replace R z (pos R z j)
abbrev atSite (z j : Num V) := loc R (index R z j)

/-- Numerical comparison data restricted to cells that really occur.
`lt` is on local sites, so it cannot inspect the canonical trace. -/
structure Comparison (D : Decoder m) (H : HeadData V) (d : Num V → Num V)
    (C : Table (Old V) Unit L (O H)) (F : Fibre H K S) where
  lt : Raw.Pred
  pr : Raw.PRPred lt
  decode : ∀ x y, InPool R d x → InPool R d y → ∀ i j, i < count R x → j < count R y →
    (lt R (R.pair (atSite R x i) (atSite R y j)) ↔
     childKey C F (exit R H) (flag R H) (child R H x i) <
     childKey C F (exit R H) (flag R H) (child R H y j))
  weak : ∀ x, InPool R d x → ∀ i j, i ≤ j → j < count R x →
    ¬lt R (R.pair (atSite R x i) (atSite R x j))
  split : ∀ x y, InPool R d x → InPool R d y → CleanLT R D (loc R x) (loc R y) →
    ∃ i, i < count R y ∧ (∀ j < i, j < count R x ∧
      ¬lt R (R.pair (atSite R x j) (atSite R y j)) ∧ ¬lt R (R.pair (atSite R y j) (atSite R x j))) ∧
    (i < count R x → lt R (R.pair (atSite R x i) (atSite R y i)))

omit [LinearOrder L] [LinearOrder K] in
theorem address (H : HeadData V) (w : ∀ n, member H R d (u n)) (n) :
    InPool R d (addr R H u n) ∧ numeral H (addr R H u n) = u n := by
  obtain ⟨i,z,e,g,f⟩ := w n
  unfold addr
  rw [f,read_num];exact ⟨⟨i,e,g⟩,rfl⟩

theorem children (names : BareRun.Named H) (s : Source R D d) (a : Compares H R D d key)
    (b : Priced H R p) (w : ∀ n, member H R d (u n)) (post : Posts R u F)
    (cmp : Comparison R D H d (pool R d H key p) F) :
    ∃ B : Children H (pool R d H key p) F u,
      B.body.len = count R ∘ addr R H u ∧ B.body.kid = child R H ∘ addr R H u ∧
      B.exit = exit R H ∧ B.uses = uses R H ∧ B.flag = flag R H := by
  have ord (i j : Num V) : (letI := numOrder H; i < j) ↔ i < j :=
    (num_lt names i j).symm.trans (Iff.of_eq (congrFun (congrFun R.less i) j))
  obtain ⟨g⟩ := grid R names
  have l := loc_pr.comp Raw.PR.id.left
  have r := loc_pr.comp Raw.PR.id.right
  obtain ⟨q,⟨form⟩,eq⟩ := rule R names ((cmp.pr.pre (l.pair r)).neg.and (cmp.pr.pre (r.pair l)).neg)
  let z := addr R H u
  have root (n) : InPool R d (z n) := (address R H w n).1
  have num (n) : numeral H (z n) = u n := (address R H w n).2
  have test (i j k) (x : k < count R (z i)) (y : k < count R (z j)) :=
    cmp.decode _ _ (root i) (root j) _ _ x y
  refine ⟨⟨exit R H,flag R H,uses R H,⟨g.row ∘ z,count R ∘ z,child R H ∘ z,
    g.rel,g.rule,?_,fun n => g.dom _,?_,q,form,?_,?_,?_⟩,?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl,rfl⟩
  · intro n y;rw [← num];exact g.read _ _
  · intro n j t;exact g.atCell _ _ ((ord _ _).mp t)
  · intro n m j h k
    have i := (ord _ _).mp h
    have t := (ord _ _).mp k
    have e := eq (index R (z n) j) (index R (z m) j)
    simp only [R.left_pair,R.right_pair] at e
    simp only [atSite] at test
    exact e.trans (by rw [test n m j i t,test m n j t i];exact
      ⟨fun p => le_antisymm (not_lt.mp p.2) (not_lt.mp p.1),fun p => ⟨p.not_lt,p.symm.not_lt⟩⟩)
  · intro n i j ij h
    have y := (ord _ _).mp h
    have v : i ≤ j := le_of_not_gt fun t => (@not_lt_of_ge _ (numOrder H).toPreorder _ _ ij)
      ((ord _ _).mpr t)
    exact le_of_not_gt fun e => cmp.weak _ (root n) _ _ v y
      ((cmp.decode _ _ (root n) (root n) _ _ (v.trans_lt y) y).mpr e)
  · intro n m h
    rw [← num m,← num n] at h
    obtain ⟨i,t,pre,diff⟩ := cmp.split _ _ (root m) (root n) ((a _ _ (root m) (root n)).mp h)
    refine ⟨i,(ord _ _).mpr t,?_,fun g => (test _ _ _ ((ord _ _).mp g) t).mp (diff ((ord _ _).mp g))⟩
    intro j l
    have v := (ord _ _).mp l
    obtain ⟨b,h,g⟩ := pre j v
    exact ⟨(ord _ _).mpr (v.trans t),(ord _ _).mpr b,le_antisymm
      (le_of_not_gt (mt (test _ _ _ b (v.trans t)).mpr h))
      (le_of_not_gt (mt (test _ _ _ (v.trans t) b).mpr g))⟩
  · intro n j t
    rw [← num n]
    exact closed R names s a b (root n) (direct R ((ord _ _).mp t))
  · intro n j t y e
    rcases result R H s (root n) (direct R (j := j) ((ord _ _).mp t)) with ⟨c,_⟩|⟨c,f,_⟩
    · cases c.symm.trans e
    exact Option.some.inj (c.symm.trans e) ▸ f
  · intro n j t y h
    exact (protects R s (root n) (direct R (j := j) ((ord _ _).mp t)) h).trans (num n)
  intro n j t x e _
  have v := direct R (z := z n) (j := j) ((ord _ _).mp t)
  rcases result R H s (root n) v with ⟨c,_⟩|⟨_,_,f⟩
  · cases c.symm.trans e
  exact post x ⟨n,z n,_,(num n).symm,v.1,v.2.1,f,rfl⟩
end
end R5WBranches
