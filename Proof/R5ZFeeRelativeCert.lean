import R5ZFeeRelativeSheet
import R5ZChainCost
/-! 直接以有限格清单验证原生有序表。可用行的本名无界，按被查格的高度截断。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Fee.Pieces.Forest.Relative.Cert
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5ZChain (Law pieces pieces_iff fee)
noncomputable section
abbrev Cell := Addr × ℕ
abbrev Grid := ℕ → List Cell
variable {A : Table} {G : Grid} {n i x j d r : ℕ} {h g H : Addr}

def bit (G : Grid) : Bits := fun h i j => (h,i) ∈ G j

def bases (G : Grid) (i : ℕ) : List Addr := (G i).map Prod.fst

def menu (G : Grid) (i : ℕ) (h : Addr) := bases G i ++
  ((List.range (h.deg+1)).map (Addr.sky.tip i) ++
    (bases G i).flatMap (fun a => (List.range a.deg).map (a.tip i)))

theorem menu_mem (p : Loc (bit G) i g) (v : g ≤ h) (b : h ≤ Addr.sky.tip i h.deg) :
    g ∈ menu G i h := by
  rw [menu,List.mem_append,List.mem_append]
  rcases p.atCol with a|⟨P,d,rfl,t⟩
  · exact .inl (List.mem_map.mpr ⟨(_,g.q),a,rfl⟩)
  right
  rcases t with rfl|t
  · exact .inl (List.mem_map.mpr ⟨d,List.mem_range.mpr (Nat.lt_succ_iff.mpr (le_of_not_gt
      (fun l => (Addr.tip_right _ _ l).not_ge (v.trans b)))),rfl⟩)
  by_cases e : P = Addr.sky
  · subst P
    exact .inl (List.mem_map.mpr ⟨d,List.mem_range.mpr (Nat.lt_succ_iff.mpr (le_of_not_gt
      (fun l => (Addr.tip_right _ _ l).not_ge (v.trans b)))),rfl⟩)
  exact .inr (List.mem_flatMap.mpr ⟨P,List.mem_map.mpr ⟨(P,P.q),t,rfl⟩,
    List.mem_map.mpr ⟨d,List.mem_range.mpr ((Addr.permits_iff e).mp p.valid.2.2),rfl⟩⟩)

def admissible (h : Addr) : Bool := match h with
  | .tip .sky _ _ => true
  | .tip (.tip .sky i d) j t => decide (i < j ∧ t < d)
  | _ => false

theorem valid (e : admissible h) : h.Valid := by
  unfold admissible at e
  split at e
  · exact ⟨trivial,Nat.zero_le _,trivial⟩
  · exact ⟨⟨trivial,Nat.zero_le _,trivial⟩,(of_decide_eq_true e).1,(of_decide_eq_true e).2⟩
  contradiction

def placed (G : Grid) (i : ℕ) (h : Addr) : Bool :=
  decide ((h,h.q) ∈ G i) || match h with
    | .sky => false
    | .tip P k _ => decide (k = i ∧ (P = .sky ∨ (P,P.q) ∈ G i))

theorem located (a : admissible h) (p : placed G i h) : Loc (bit G) i h := by
  refine ⟨valid a,?_⟩
  rcases Bool.or_eq_true_iff.mp p with b|b
  · left;change (h,h.q) ∈ G i;exact of_decide_eq_true b
  cases h with
  | sky => contradiction
  | tip P k d =>
    obtain ⟨rfl,c⟩ := of_decide_eq_true (show decide (k = i ∧ (P = .sky ∨ (P,P.q) ∈ G i)) = true from b)
    exact .inr ⟨_,_,rfl,c⟩

def branchTest (G : Grid) (j i : ℕ) (h : Addr) :=
  ((G j ++ G i).all fun p => decide (p.2 < i → p.1 ≤ h → (p ∈ G j ↔ p ∈ G i)))

def domTest (G : Grid) (j i : ℕ) := (G j).all fun p =>
  decide (p.2 < i → p ∉ G i → ∃ z ∈ G i, p.2 < z.2 ∧ z.2 < i ∧ z ∉ G j)

def test (G : Grid) (n j : ℕ) := ((G j).all fun p =>
  admissible p.1 && placed G p.2 p.1 && decide (p.2 < j ∧ j < n) &&
  branchTest G j p.2 p.1 && decide (p.1 ≤ Addr.sky.tip p.2 p.1.deg) &&
  (menu G p.2 p.1).all (fun g => decide (g ≤ p.1 → (g,p.2) ∈ G j))) &&
  (List.range j).all (domTest G j)

theorem verified (check : ∀ j, test G n j) : ∃ T : Table, T.bit = bit G ∧ T.n = n ∧ T.Ordered := by
  have c := check
  simp only [test,domTest,branchTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    List.mem_range] at c
  have w : ∀ ⦃h i j⦄, bit G h i j → j < n := fun ⦃h i j⦄ t =>
    ((c j).1 (h,i) t).1.1.1.2.2
  have o : ∀ ⦃i j⦄, i < j → Dom (col (bit G) j) (col (bit G) i) i := by
    intro i j l r h y t b
    obtain ⟨⟨g,k⟩,a,z,u,v⟩ := (c j).2 _ l (h,r) t y b
    exact ⟨_,_,z,u,a,v⟩
  have f : ∀ j, Fits (bit G) j (col (bit G) j) := by
    intro j
    have atBit := (c j).1
    constructor
    · intro h i t
      obtain ⟨⟨⟨⟨⟨a,b⟩,z⟩,_⟩,_⟩,_⟩ := atBit (h,i) t
      exact ⟨located a b,z.1⟩
    · intro h i g k t l a
      have f := (atBit (h,i) t).1.1.2
      exact ⟨fun z => (f (g,k) (List.mem_append.mpr (.inl z)) l a).mp z,
        fun z => (f (g,k) (List.mem_append.mpr (.inr z)) l a).mpr z⟩
    · intro h i g t a b
      exact (atBit (h,i) t).2 g (menu_mem a b (atBit (h,i) t).1.2) b
    · exact ((bases G j).finite_toSet).subset (fun h ⟨i,a⟩ => List.mem_map.mpr ⟨(h,i),a,rfl⟩)
    intro h i t;exact o (atBit (h,i) t).1.1.1.2.1
  exact ⟨⟨n,bit G,w,f⟩,rfl,rfl,o⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Cert
