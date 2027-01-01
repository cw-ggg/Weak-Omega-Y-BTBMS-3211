import R5ZChainArmsCeiling

/-! 只有底行时一字价足够。按原生降峰和每一份列移位核验。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY.Cap (label)
open WeakE.Cover (Letter)
variable {T : Table} {h g u : Addr} {a x n i j t k : ℕ}

def basic : Rates := fun h _ _ => [label (h.q-2)]
def predecessor (h : Addr) : List Letter := if h.q = 0 then [] else [label (h.q-3)]

theorem base_small (l : 4 ≤ i) (e : T h i j) : Small (basic h i j) (i-2) := by
  have := (loc e).root
  intro v m;rw [List.mem_singleton.mp m];exact R5ZChain.HZY.Cap.legal (by omega)

theorem base_budget (o : Ground T) (q : T.Peak x h a) (l : 4 ≤ a) :
    Budget (x-2) (predecessor h) (basic h a x) := by
  have z := q.left
  refine ⟨List.pairwise_singleton _ _,by simp [basic],LetterHeight.bot_lt _ _,?_,?_,?_⟩
  · unfold predecessor;split
    · exact List.nil_lt_cons _ _
    have m : 4 ≤ h.q := by
      rcases o.zero (by omega) q.bit with rfl|⟨r,k,_,rfl⟩
      · contradiction
      exact k
    exact List.cons_lt_cons_iff.mpr (.inl (label_lt.mpr (by omega)))
  · unfold predecessor;split <;> simp [WordPrice.Desc]
  intro y m;unfold predecessor at m;split at m
  · contradiction
  have := (loc q.bit).root
  rw [List.mem_singleton.mp m];exact R5ZChain.HZY.Cap.legal (by omega)

theorem base_lower (o : Ground T) (q : T.Peak x h a) (l : 4 ≤ a) (d : T g i x) (e : g < h) :
    basic g i x ≤ predecessor h := by
  have z := q.left
  obtain rfl|⟨r,u,_,rfl⟩ := o.zero (l.trans z.le) q.bit
  · exact (e.not_ge (minG d)).elim
  have m : g.q < r := by
    rcases o.zero (l.trans z.le) d with rfl|⟨v,_,_,rfl⟩
    · exact (by omega : 0 < r)
    change v < r
    rcases lt_trichotomy v r with t|rfl|t
    · exact t
    · exact (lt_irrefl _ e).elim
    exact (e.asymm (Addr.tip_left .sky t 0 0)).elim
  rw [predecessor,if_neg (by exact (by omega : r ≠ 0))]
  have b : g.q-2 ≤ r-3 := by omega
  change [label (g.q-2)] ≤ [label (r-3)]
  rcases b.eq_or_lt with f|f
  · rw [f]
  exact (List.cons_lt_cons_iff.mpr (.inl (label_lt.mpr f))).le

theorem base_move (l : 4 ≤ a) (b : T u i j) :
    cost basic x a k u i j = shifted x a k (basic u i j) := by
  have e : mv x a k u.q - 2 = WeakE.Cover.slide (x-2) (a-2) k (u.q-2) := by
    rcases lt_or_ge u.q 4 with y|y
    · rw [show mv x a k u.q = u.q from push_left (y.trans_le l)]
      exact (if_pos (by omega : u.q-2 < a-2)).symm
    exact adjust l y _ _
  rw [cost,basic,Addr.q_map (Table.pos b),e];rfl
end R5ZChainArms
