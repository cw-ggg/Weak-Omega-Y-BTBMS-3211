import R5ZTipOrderCross

namespace R5ZTipOrder
open R5ZTipStruct (Tip Packet collect)
open R5ZTipCompress (positions)
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]
  {A : Book X} {B : Book Z} {m M : ℕ}
  {as l : List (Tip X)} {bs t : List (Tip Z)}

/-- 在旧名区逐个固定，把两列共同高名移到双方相同的新格。 -/
structure Shift (m M : ℕ) (as : List (Tip X)) (bs : List (Tip Z))
    (l : List (Tip X)) (t : List (Tip Z)) (π : ℕ → ℕ) : Prop where
  old : ∀ i < m, π i = i
  strict : StrictMono π
  high : ∀ (i : ℕ) x y, as[i]? = some x → bs[i]? = some y →
    ∃ j : ℕ, π (m+i) = M+j ∧ l[j]? = some x ∧ t[j]? = some y

omit [LinearOrder Z] [SizeOf Z] in
theorem shift (a : A.Ordered as) (h : A.Ordered l) (e : Extends as bs l t)
    (d : as.length = bs.length) (u : m ≤ M) : ∃ π, Shift m M as bs l t π := by
  classical
  have loc (i : ℕ) : ∃ j : ℕ, (i < as.length → j < l.length ∧
      l[j]? = as[i]? ∧ t[j]? = bs[i]?) ∧ (as.length ≤ i → j = l.length + (i-as.length)) := by
    by_cases k : i < as.length
    · have r : i < bs.length := by omega
      obtain ⟨j,g,f⟩ := e i _ _ (List.getElem?_eq_getElem k) (List.getElem?_eq_getElem r)
      exact ⟨j,fun _ => ⟨(List.getElem?_eq_some_iff.mp g).choose,
        g.trans (List.getElem?_eq_getElem k).symm,f.trans (List.getElem?_eq_getElem r).symm⟩,
        fun z => (k.not_ge z).elim⟩
    exact ⟨_,fun r => (k r).elim,fun _ => rfl⟩
  choose f g using loc
  have s : StrictMono f := by
    intro i j v
    by_cases r : j < as.length
    · have k : i < as.length := by omega
      have P := List.getElem?_eq_getElem k
      have Q := List.getElem?_eq_getElem r
      have z := (positions (m:=0) (List.pairwise_map.mp (Book.sorted a)) P Q).2.2.mp
        (Nat.add_lt_add_left v _)
      have p := (g i).1 k
      have q := (g j).1 r
      exact Nat.add_lt_add_iff_left.mp ((positions (m:=0) (List.pairwise_map.mp (Book.sorted h))
        (p.2.1.trans P) (q.2.1.trans Q)).2.2.mpr z)
    rw [(g j).2 (by omega)]
    by_cases k : i < as.length
    · have := ((g i).1 k).1;omega
    rw [(g i).2 (by omega)];omega
  refine ⟨fun i => if i < m then i else M + f (i-m),fun _ k => if_pos k,?_,?_⟩
  · intro i j r
    dsimp;split_ifs <;> first | omega | exact Nat.add_lt_add_left (s (by omega)) _
  intro i x y k r
  have w := (g i).1 (List.getElem?_eq_some_iff.mp k).choose
  exact ⟨_,by simp,w.2.1.trans k,w.2.2.trans r⟩
end R5ZTipOrder
