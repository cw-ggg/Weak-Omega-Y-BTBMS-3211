import R5SeriesFigureEdge
import R5SeriesFigurePrevious

/-! 任意有限公开路径及其末项全部一代。 -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace R5Series.Figure
open R5Translator (EqualRank figuresPlus)

variable {K j n : ℕ} {p : Data}

def Domain (p : Data) := (∃ K, Reach K p) ∨ Edge.Output p

def Paired (p : Data) := figuresPlus.toOrdinary p.1 = some p.2 ∧
  figuresPlus.toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2

theorem plus_graph (s : List ℕ) (x : BTBMS.Forest) :
    figuresPlus.toOrdinary s = some x ↔ Domain (s,x) := by
  rw [figuresPlus,R5Translator.Translation.merge_iff,Domain,← graph,← Edge.graph];rfl

theorem plus_inverse (s : List ℕ) (x : BTBMS.Forest) :
    figuresPlus.toOrdinary s = some x ↔ figuresPlus.toWeak x = some s := figuresPlus.inverse s x

theorem Domain.pair (h : Domain p) : Paired p := by
  have f := (plus_graph p.1 p.2).mpr h
  exact ⟨f,(plus_inverse _ _).mp f,figuresPlus.sound f⟩

theorem Reach.all (h : Reach K p) : Paired p := Domain.pair (.inl ⟨_,h⟩)

theorem Reach.sub (h : Reach K p) (w : width p = j+1) (l : 3 ≤ j) (n : ℕ) : Domain (next p n) := by
  rcases (Nat.zero_le (top p j)).eq_or_lt with a|a
  · have b : Last j p := ⟨l,w,by rw [h.adjacent l (by omega),← a],_,h⟩
    cases n with
    | zero => rw [b.zero];exact .inl ⟨_,.pre h l⟩
    | succ n => exact .inr ⟨j,p,n,b,rfl⟩
  exact .inl ⟨_,.copy h w l a n⟩

theorem Reach.children (h : Reach K p) (w : 3 < width p) (n : ℕ) : Paired (next p n) :=
  (h.sub (j:=width p-1) (by omega) (by omega) n).pair

theorem grandchildren (K n m : ℕ) : Reach K (next (seed K (n+1)) m) := by
  apply Reach.copy (.start _) (j:=3+n) (by rw [width_seed,Nat.add_assoc]) (by omega)
  rw [seed_pivot];omega

theorem second (K n m : ℕ) :
    Paired (raw (OmegaY.PTO.child (OmegaY.PTO.child (eight (K+1)) (n+1)) m)
      (R5PointAnchor.child (R5PointAnchor.child (Ord.V (K+1) 2) (n+1)) m)) := by
  have u := (grandchildren K n m).all
  rw [raw_seed,raw_next] at u;exact u

theorem third (K n m t : ℕ) (w : 0 < n+m) :
    Paired (raw (OmegaY.PTO.child (OmegaY.PTO.child (OmegaY.PTO.child (eight (K+1)) (n+1)) m) t)
      (R5PointAnchor.child (R5PointAnchor.child (R5PointAnchor.child (Ord.V (K+1) 2) (n+1)) m) t)) := by
  have a := (good_seed K (n+1)).release (j:=3+n) (by rw [width_seed,Nat.add_assoc]) (by omega)
    (by rw [seed_pivot];omega) m
  have l := a.long (by rw [seed_pivot];omega)
  have u := (grandchildren K n m).children (by omega) t
  rw [raw_seed,raw_next,raw_next] at u;exact u

end R5Series.Figure
