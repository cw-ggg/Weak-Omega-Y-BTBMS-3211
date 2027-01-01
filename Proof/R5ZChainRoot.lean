import R5ZChainFee
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

/-- 两处锚点，第一处没有前件，第二处只承接首列的最低位。 -/
def Anchor (A : Table) (x : ℕ) := ∀ ⦃a i⦄, A a i x → a = G ∧ i = 0

theorem Anchor.lt (v : Anchor A x) (p : A h i x) (k : ℕ) : h < bare x k := by
  obtain ⟨rfl,rfl⟩ := v p
  exact Addr.tip_left _ (Table.lt p) _ _

theorem Anchor.local_cases (v : Anchor A x) (p : Loc A x h) :
    A G 0 x ∧ h = G ∨ ∃ k, h = bare x k := by
  rcases p.atCol with a|⟨P,k,rfl,e⟩
  · obtain ⟨rfl,t⟩ := v a;exact .inl ⟨a,rfl⟩
  rcases e with rfl|b
  · exact .inr ⟨k,rfl⟩
  obtain ⟨rfl,t⟩ := v b
  exact (Nat.not_lt_zero k p.valid.2.2).elim

theorem Anchor.weight (v : Anchor A x) (w : Law A W n) (l : x < n) (k : ℕ) :
    W (bare x k,x) = 1 := by
  have a := split_fee w l (bare x k)
  rw [floor_all (fun ⦃_ _⦄ b => (v.lt b k).le)] at a;omega

theorem Anchor.Gweight (v : Anchor A x) (w : Law A W n) (l : x < n) : W (G,x) = 1 := by
  have a := split_fee w l G
  rw [floor_all (fun ⦃_ _⦄ b => (v b).1.le)] at a;omega

def shell (x : ℕ) := if x = 0 then 0 else 1

def baseSet (x i : ℕ) : Finset Bit := if x = 0 then ∅ else {(G,i)}

theorem baseSet_fee (v : W (G,i) = m) : (baseSet x i).sum W = shell x * m := by
  unfold baseSet shell;split <;> simp [v]

theorem baseSet_mem (a : Addr) : (a,j) ∈ baseSet x i ↔ x ≠ 0 ∧ a = G ∧ j = i := by
  unfold baseSet;split <;> simp_all

def stems (x k : ℕ) : Finset Bit := (Finset.range (k+1)).image fun d => (bare x d,x)

theorem stem_mem {k : ℕ} : (h,i) ∈ stems x k ↔ ∃ d, d ≤ k ∧ h = bare x d ∧ i = x := by
  simp only [stems,Finset.mem_image,Finset.mem_range,Prod.mk.injEq,Nat.lt_succ_iff,eq_comm]

theorem Anchor.single (v : Anchor A x) (b : x ≠ 0 → A G 0 x) (o : A.Ordered)
    (w : Law A W n) (l : x < n) (k : ℕ) :
    fee W (clip A x (bare x k) (bare x k)) = fee W (col A x) + (shell x + (k+1)) := by
  have e : ∀ a i, (a,i) ∈ (baseSet x x ∪ stems x k) ↔ i = x ∧ Loc A x a ∧ a ≤ bare x k := by
    intro a i;rw [Finset.mem_union,baseSet_mem,stem_mem]
    constructor
    · rintro (⟨u,rfl,rfl⟩|⟨d,y,rfl,rfl⟩)
      · exact ⟨rfl,dest (b u),(v.lt (b u) k).le⟩
      exact ⟨rfl,Loc.head _ _ _,(bare_mono _).monotone y⟩
    rintro ⟨rfl,p,y⟩
    rcases v.local_cases p with ⟨s,rfl⟩|⟨d,rfl⟩
    · exact .inl ⟨(Table.lt s).ne',rfl,rfl⟩
    exact .inr ⟨_,(bare_mono _).le_iff_le.mp y,rfl,rfl⟩
  have d : Disjoint (baseSet x x) (stems x k) := by
    rw [Finset.disjoint_left]
    rintro ⟨a,i⟩ p q
    obtain ⟨u,rfl,_⟩ := (baseSet_mem a).mp p
    obtain ⟨r,_,a',_⟩ := stem_mem.mp q
    exact (v.lt (b u) r).ne a'
  have y : (stems x k).sum W = k+1 := by
    rw [stems,Finset.sum_image (fun _ _ _ _ a => (bare_mono _).injective (congrArg Prod.fst a))]
    simp [v.weight w l]
  rw [clip_fee o (show Loc A x (bare x k) from Loc.head _ _ _) le_rfl _ e,Finset.sum_union d,baseSet_fee (v.Gweight w l),
    y,Nat.mul_one,floor_all (fun ⦃_ _⦄ p => (v.lt p k).le)]
end
end R5ZChain
