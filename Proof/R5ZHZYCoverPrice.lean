import R5ZHZYCover
/-! 在任意模型的 R5WPrices.word 上数满额字母。只列出外部有界的下标，
不要求整个前缀或低价词标准有限。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZHZYCover.Price
open R5WPrices R5WCode R5WChanges OneY.PairPTO.ACA
variable {N A : Type} [LinearOrder N] [LinearOrder A] {m b : ℕ} {S e : A}
  {f : N → A} {k : N} {u v : N → WithBot A}

/-- 满额后只记录最后一个 S 之后的下标，之前的低字母会被删除。 -/
structure Prefix (m b : ℕ) (S e : A) (f : N → A) (k : N) where
  bound : ∀ i < k, f i ≤ S
  high : List N
  once : high.Nodup
  exactHigh : ∀ i, i ∈ high ↔ i < k ∧ f i = S
  quota : high.length ≤ m
  rest : high.length = m → ∃ tail : List N, tail.Nodup ∧ tail.length ≤ b ∧
    (∀ i, i ∈ tail ↔ i < k ∧ ∀ j ∈ high, j < i) ∧ ∀ i ∈ tail, f i = e

structure Shape (m b : ℕ) (S e : A) (u : N → WithBot A) where
  anti : Antitone u
  bound : ∀ i, u i ≤ ↑S
  high : List N
  once : high.Nodup
  exactHigh : ∀ i, i ∈ high ↔ u i = ↑S
  quota : high.length ≤ m
  rest : high.length = m → ∃ tail : List N, tail.Nodup ∧ tail.length ≤ b ∧
    (∀ i, i ∈ tail ↔ u i ≠ ⊥ ∧ u i < ↑S) ∧ ∀ i ∈ tail, u i = ↑e

section
variable [Zero N] {W : ℕ → N → N → Prop} {R : RawModel W} {n : ℕ} {D : Decoder n} {c : N}

/-- 每一实际最高头在正规化时保留且只出现一次。 -/
theorem compress (r : Reads R D c f k) (a : Prefix m b S e f k) (low : e < S) :
    ∃ q : Shape m b S e (word R D c f k), q.high.length = a.high.length := by
  let posOf := count R D c k
  have top (i) (h : i ∈ a.high) : keep R D c k i := by
    obtain ⟨l,p⟩ := (a.exactHigh _).mp h
    exact (r.iff_keep l).mpr fun j g _ => (a.bound j g).trans_eq p.symm
  have unique (l : List N) (o : l.Nodup) (h : ∀ i ∈ l, keep R D c k i) : (l.map posOf).Nodup := by
    apply o.map_on
    intro i hi j hj eq
    exact le_antisymm (le_of_not_gt fun t => (inc R D (h _ hj) t).ne eq.symm)
      (le_of_not_gt fun t => (inc R D (h _ hi) t).ne eq)
  let w := word R D c f k
  have pick (s) (h : w s ≠ ⊥) : ∃ i, i < k ∧ keep R D c k i ∧ posOf i = s := by
    exact pos R D (lt_of_not_ge fun t => h (dif_neg t.not_gt))
  have eq : (a.high.map posOf).length = a.high.length := List.length_map _
  refine ⟨⟨r.anti,?_,_,unique _ a.once top,?_,eq.trans_le a.quota,?_⟩,eq⟩
  · intro i
    by_cases l : w i = ⊥
    · exact l.trans_le bot_le
    obtain ⟨j,g,t,rfl⟩ := pick i l
    exact (at_keep R D f g t).trans_le (WithBot.coe_le_coe.mpr (a.bound j g))
  · intro i
    rw [List.mem_map]
    constructor
    · rintro ⟨j,g,rfl⟩
      obtain ⟨l,p⟩ := (a.exactHigh _).mp g
      exact (at_keep R D f l (top j g)).trans (congrArg _ p)
    intro h
    obtain ⟨j,l,p,rfl⟩ := pick i (fun l => WithBot.coe_ne_bot (h.symm.trans l))
    exact ⟨j,(a.exactHigh _).mpr ⟨l,WithBot.coe_injective ((at_keep R D f l p).symm.trans h)⟩,rfl⟩
  intro full
  obtain ⟨t,o,bnd,hit,bare⟩ := a.rest (eq.symm.trans full)
  have late (i) (hi : i ∈ t) : keep R D c k i := by
    obtain ⟨l,g⟩ := (hit _).mp hi
    exact (r.iff_keep l).mpr fun j gj h => (bare j ((hit _).mpr ⟨gj,fun x hx =>
      (g x hx).trans h⟩)).trans_le (bare i hi).symm.le
  have value (i) (hi : i ∈ t) : w (posOf i) = ↑e :=
    (at_keep R D f ((hit _).mp hi).1 (late i hi)).trans (congrArg _ (bare _ hi))
  refine ⟨_,unique _ o late,(List.length_map _).trans_le bnd,?_,?_⟩
  · intro i
    rw [List.mem_map]
    constructor
    · rintro ⟨j,g,rfl⟩
      change w (posOf j) ≠ ⊥ ∧ w (posOf j) < ↑S
      rw [value j g];exact ⟨WithBot.coe_ne_bot,WithBot.coe_lt_coe.mpr low⟩
    rintro ⟨g,h⟩
    obtain ⟨j,l,p,rfl⟩ := pick i g
    have lt := WithBot.coe_lt_coe.mp ((at_keep R D f l p).symm.trans_lt h)
    refine ⟨j,(hit j).mpr ⟨l,fun x hx => ?_⟩,rfl⟩
    obtain ⟨u,v⟩ := (a.exactHigh x).mp hx
    rcases lt_trichotomy x j with q|rfl|q
    · exact q
    · exact (lt.ne v).elim
    exact (lt.not_ge (v.symm.trans_le ((r.iff_keep l).mp p x u q))).elim
  intro i g
  obtain ⟨j,h,rfl⟩ := List.mem_map.mp g
  exact value j h
end
end R5ZHZYCover.Price
