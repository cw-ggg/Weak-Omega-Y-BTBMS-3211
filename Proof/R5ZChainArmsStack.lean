import R5ZChainArmsDrop

/-! 加价链的长度下界。较早的控制可反复按原生降峰移去。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open WeakE.Cover (Letter)
variable {A : Table} {h g : Addr} {a x i j t m : ℕ} {F : Table → Count → Prop} {p : Count}

structure Levels (A : Table) (i t : ℕ) : Prop where
  old : ∀ r, 5 ≤ r → r ≤ t → A (branchAt 4 r) i (i+1)
  top : RecordEdge A (branchAt 4 t) i (i+1)

theorem last_record (b : A h i (i+1)) (u : ∀ ⦃g⦄, A g i (i+1) → g ≤ h) : RecordEdge A h i (i+1) :=
  ⟨⟨b,fun ⦃_ _⦄ v _ => Nat.le_of_lt_succ (Table.lt v)⟩,u⟩

theorem Levels.before (z : Levels A i t) (q : A.Peak (i+1) h a) (d : a < i) : Levels q.down i t := by
  have b : branchAt 4 t < h := (q.high z.top.bit).1.lt_of_ne fun e => d.not_ge ((q.high z.top.bit).2 e)
  have w := q.right_iff (g:=branchAt 4 t) d.le
  refine ⟨?_,last_record (w.mpr ⟨z.top.bit,b⟩) (fun ⦃_⦄ v => z.top.maxAt ((q.right_iff d.le).mp v).1)⟩
  intro r y f;refine (q.right_iff d.le).mpr ⟨z.old r y f,?_⟩
  rcases f.eq_or_lt with rfl|f
  · exact b
  exact (Addr.tip_left _ f 0 0).trans b

theorem Levels.lower (z : Levels A i (t+1)) (q : A.Peak (i+1) (branchAt 4 (t+1)) i)
    (l : 5 ≤ t) (d : 4 ≤ i) (o : Layer A) : Levels q.down i t := by
  have w (r) (v : 5 ≤ r) (b : r ≤ t) : q.down (branchAt 4 r) i (i+1) :=
    (q.right_iff le_rfl).mpr ⟨z.old r v (by omega),Addr.tip_left _ (Nat.lt_succ_of_le b) _ _⟩
  refine ⟨w,last_record (w t l le_rfl) ?_⟩
  intro g u
  obtain ⟨v,b⟩ := (q.right_iff le_rfl).mp u
  exact next_tip (o.kinds (by omega) v) l b

def Used (F : Table → Count → Prop) : Set (List Letter) :=
  {w | ∃ A p i t, F A p ∧ Levels A i t ∧ w = (p (branchAt 4 t) i (i+1)).val}

def below (S : Finset (List Letter)) (w : List Letter) := S.filter (· ≤ w)

theorem below_mono (S : Finset (List Letter)) {v w : List Letter} (d : v ≤ w) : below S v ⊆ below S w := by
  intro _ e;obtain ⟨o,t⟩ := Finset.mem_filter.mp e;exact Finset.mem_filter.mpr ⟨o,t.trans d⟩

theorem below_lt {S : Finset (List Letter)} {v w : List Letter} (d : v < w) (e : w ∈ S) :
    (below S v).card < (below S w).card := by
  refine Finset.card_lt_card ⟨below_mono S d.le,?_⟩
  intro b;exact d.not_ge (Finset.mem_filter.mp (b (Finset.mem_filter.mpr ⟨e,le_rfl⟩))).2
end R5ZChainArms
