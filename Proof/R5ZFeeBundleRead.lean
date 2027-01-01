import R5ZFeeReadBody
/-! 真实副列的起止点取自 `rawRanges`。去根略去已收下的子树后，以第一实位查 D/S 类别和名次。 -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
namespace R5Z.Fee.Pieces
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {i j x m f r u v : ℕ} {g h H : Addr} {s : Symbol} {L : List (ℕ × ℕ)}
    {γ β ν : Type} {stop : ℕ → ℕ}

def bodySites (A : Table) (stop : ℕ → ℕ) (u v : ℕ) :=
  (List.range' (u+1) (v-(u+1))).filter (fun i => decide (¬ Skipped A u (pricePlus A) stop i))

theorem body_start (k : Issuer A f m h) (t : after A f < limit f m h)
    (p : RootRange A (mirror f m h) (f+1) v) (stop : ℕ → ℕ) :
    (bodySites A stop (f+1) v).head? = if f+2 < v then some (f+2) else none := by
  rw [bodySites]
  split
  next l =>
    have n : ¬ Skipped A (f+1) (pricePlus A) stop (f+2) := by
      rintro ⟨j,y,b,o⟩
      have e := b.elim Eq.le (fun h => h.left.le)
      obtain rfl : j = f+2 := by omega
      exact first_visible k t p l _ _ o
    rw [show v-(f+1+1) = (v-(f+3))+1 by omega,List.range'_succ,List.filter_cons,if_pos (decide_eq_true n)];rfl
  next y => rw [Nat.sub_eq_zero_of_le (le_of_not_gt y)];rfl

/-- 给出实际首位以后的递归内容。头号及是否读取首树都由实表决定。 -/
structure Contents (γ β ν : Type) where
  core : γ
  low : β
  more : List (Tree γ β)
  tail : ν

abbrev Fill (γ β ν : Type) := ℕ → ℕ → ℕ → ℕ → Contents γ β ν

def startTree (a : Contents γ β ν) (j : ℕ) : Tree γ β := toLex (toLex (j,a.core),a.low)

def hasBody (a : Contents γ β ν) (j : Option ℕ) : Bundle γ β ν :=
  toLex (match j with | none => [] | some b => startTree a b :: a.more,a.tail)

theorem tree_number (a : Contents γ β ν) (j : Option ℕ) : ((ofLex (hasBody a j)).1.head?).map tagNumber = j := by
  cases j <;> rfl

variable [LinearOrder ν] [OrderBot ν] {D : Fill γ β ν}

def readBundle (A : Table) (stop : ℕ → ℕ) (D : Fill γ β ν) (m : ℕ) (z : ℕ × ℕ) : Bundle γ β ν :=
  match (bodySites A stop z.1 z.2).head? with
  | none => toLex ([],⊥)
  | some i => hasBody (D m z.1 z.2 i) (bodyTag A m (i-1) z.2)

def readBundles (A : Table) (stop : ℕ → ℕ) (D : Fill γ β ν) (f m : ℕ) (h : Addr) :=
  (rawRanges A f m h).map (readBundle A stop D m)

theorem read_count (A : Table) (stop : ℕ → ℕ) (D : Fill γ β ν) (f m : ℕ) (h : Addr) :
    (readBundles A stop D f m h).length = (mirrors A f m h).length := by
  rw [readBundles,List.length_map,rawRanges,ranges_size]

theorem read_first (k : Issuer A f m h) (t : after A f < limit f m h)
    (p : RootRange A (mirror f m h) (f+1) v) (stop : ℕ → ℕ) (D : Fill γ β ν) :
    (ofLex (readBundle A stop D m (f+1,v))).1.head?.map tagNumber = bodyTag A m (f+1) v := by
  simp only [readBundle,body_start k t p]
  by_cases l : f+2 < v
  · rw [if_pos l];exact tree_number _ _
  rw [if_neg l,bodyTag,if_neg (fun e => l e.1)];rfl

theorem bundles_number (o : A.Ordered) (k : Issuer A f m h) (t : after A f < limit f m h)
    (stop : ℕ → ℕ) (D : Fill γ β ν) :
    ((readBundles A stop D f m h).head?.bind fun x => (ofLex x).1.head?).map tagNumber = rawTag A f m h := by
  have c := raw_ranges o t
  unfold rawTag readBundles
  generalize rawRanges A f m h = W at c ⊢
  generalize rawStop A f m h = endAt at c
  cases c with
  | nil => rfl
  | cons p _ => exact read_first k t p _ _
end
end R5Z.Fee.Pieces
