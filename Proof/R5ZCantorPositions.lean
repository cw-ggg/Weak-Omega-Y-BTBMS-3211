import R5ZCantorReletter
import R5ZCantorTreeExchange
/-! Comparing two real heads uses the indices of their joint directory. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Cantor.Queries
variable {α β γ : Type} {N : Names α} {M : Names β} {K : Names γ}
variable {xs : List α} {ys : List β} {C : Codec α} {D : Codec β}
variable {f : α → Option β} {k : β → Option γ} {g : α → Option γ}

theorem On.complete (p : On N M f xs) : ∃ ys, xs.mapM f = some ys := by
  refine Table.map_all.mpr fun x m => ?_
  obtain ⟨y,e,_⟩ := (p.values _ m).2
  exact ⟨_,e⟩

theorem On.target (p : On N M f xs) {x : α} (m : x ∈ xs) {y : β} (e : f x = some y) : Fixed M y := by
  obtain ⟨t,v,q⟩ := (p.values _ m).2
  exact Option.some.inj (v.symm.trans e) ▸ q

theorem On.after (p : On N M f xs) (z : xs.mapM f = some ys)
    (t : On N K g xs) (h : ∀ x ∈ xs, (f x).bind k = g x) : On M K k ys := by
  have m := Table.map_iff.mp z
  have e : ∀ x ∈ xs, ∀ y, f x = some y → k y = g x := by
    intro x i y r
    simpa only [r,Option.bind_some] using h x i
  constructor
  · intro y i
    obtain ⟨x,l,r⟩ := Table.memberRight m i
    rw [e _ l _ r]
    exact ⟨p.target l r,(t.values _ l).2⟩
  intro a i b j v u w l r
  obtain ⟨x,o,q⟩ := Table.memberRight m i
  obtain ⟨y,s,d⟩ := Table.memberRight m j
  have less : N.score x < N.score y := by
    rcases lt_trichotomy (N.score x) (N.score y) with a'|a'|a'
    · exact a'
    · obtain rfl := N.identify _ _ (p.values _ o).1 a'
      obtain rfl := Option.some.inj (q.symm.trans d)
      exact (lt_irrefl _ v).elim
    exact (v.not_ge (p.lt _ s _ o a' _ _ d q).le).elim
  exact t.lt _ o _ s less u w ((e _ o _ q).symm.trans l) ((e _ s _ d).symm.trans r)

theorem On.identical (t : ∀ x ∈ xs, Fixed N x) : On N N some xs := by
  refine ⟨fun x m => ⟨t _ m,x,rfl,t _ m⟩,?_⟩
  intro x _ y _ h b c e i
  obtain rfl := Option.some.inj e
  obtain rfl := Option.some.inj i
  exact h

theorem On.reverse (p : On N M f xs) (z : xs.mapM f = some ys) {r : β → Option α}
    (h : Named.Undo f r xs) : On M N r ys := by
  refine p.after z (.identical (fun _ m => (p.values _ m).1)) ?_
  intro x m
  obtain ⟨y,l,_⟩ := (p.values x m).2
  rw [l,Option.bind_some,h _ m _ l]

namespace Reletter
variable [LinearOrder α]

def indexTo (D : Codec β) (xs : List α) (x : α) := (Table.number xs x).map D.tag

theorem indexed (c : D.Correct M) (v : Table.Valid N.score xs) : On N M (indexTo D xs) xs := by
  constructor
  · intro x m
    refine ⟨v.fixed x m,D.tag (xs.idxOf x),by simp [indexTo,Table.number,m],?_⟩
    rw [Fixed,c.tag,Small.epsilon]
  intro x m y n e a b l r
  obtain ⟨i,t,rfl⟩ := Option.map_eq_some_iff.mp l
  obtain ⟨j,s,rfl⟩ := Option.map_eq_some_iff.mp r
  rw [c.tag,c.tag]
  exact (v.increasing.lt t s).mp e

theorem indexed_tag {x : α} (D : Codec β) (m : x ∈ xs) :
    indexTo D xs x = some (D.tag (xs.idxOf x)) := by simp [indexTo,Table.number,m]
end Reletter
end R5Z.Cantor.Queries
