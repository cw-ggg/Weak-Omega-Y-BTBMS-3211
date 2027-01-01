import R5ZTipOrder
import R5ZRaiseJointYLabel
import R5ZCantorLiftLayer

namespace R5ZTipExtend
open R5Z.Cantor R5Z.Cantor.Named
open R5Z.ChargeLabel (Layer promote tree_eq)
open R5ZTipCompress (book old_valid old_lookup Link)
open R5ZTipOrder (Shift)
open R5ZTipStruct (Tip)
variable {X Z : Type} {m M : ℕ} {π : ℕ → ℕ}
  {as l : List (Tip X)} {bs t : List (Tip Z)}

/-- 单侧高名的实际位置。扩表中允许插入任意未用名。 -/
def Slots (m M : ℕ) (a b : List ℕ) (π : ℕ → ℕ) :=
  ∀ i x, a[i]? = some x → ∃ j, π (m+i) = M+j ∧ b[j]? = some x

theorem slots (s : Shift m M as bs l t π) (d : as.length = bs.length)
    (f : Tip X → ℕ) (g : Tip Z → ℕ) :
    Slots m M (as.map f) (l.map f) π ∧ Slots m M (bs.map g) (t.map g) π := by
  constructor <;> intro i x h <;> rw [List.getElem?_map] at h
  · obtain ⟨a,e,rfl⟩ := Option.map_eq_some_iff.mp h
    have u := (List.getElem?_eq_some_iff.mp e).choose
    obtain ⟨j,p,q,_⟩ := s.high i a _ e (List.getElem?_eq_getElem (by omega))
    exact ⟨j,p,by rw [List.getElem?_map,q];rfl⟩
  obtain ⟨b,e,rfl⟩ := Option.map_eq_some_iff.mp h
  have u := (List.getElem?_eq_some_iff.mp e).choose
  obtain ⟨j,p,_,q⟩ := s.high i _ b (List.getElem?_eq_getElem (by omega)) e
  exact ⟨j,p,by rw [List.getElem?_map,q];rfl⟩

def relabel (C : Codec X) (π : ℕ → ℕ) (x : X) := (C.index x).map (C.tag ∘ π)

variable {C : Codec X} {N : Names X} {a b : List ℕ} {u v : Layer}
  {r : Named ℕ X} {x y : X}

theorem tag (c : C.Correct N) (π : ℕ → ℕ) (i : ℕ) :
    relabel C π (C.tag i) = some (C.tag (π i)) := by rw [relabel,c.index];rfl

variable [LinearOrder X]
set_option maxHeartbeats 1200000

theorem across (c : C.Ready N) (old : ∀ i < m, π i = i) (strict : StrictMono π)
    (o : a.Pairwise (· < ·)) (p : b.Pairwise (· < ·)) (s : Slots m M a b π)
    (h : Matched C N (book C m a) r u) (k : Matched C N (book C M b) r v)
    (w : R5Z.ChargeLabel.Valid m u) (z : R5Z.ChargeLabel.Valid M v) :
    Across (fun i j => π i = j) (promote m u).term (promote M v).term := by
  have inc : Increasing Small.score Small.score (fun i j => π i = j) := by
    refine ⟨fun _ _ => Small.epsilon _,?_⟩
    rintro i j _ _ rfl rfl
    rw [Small.increase.lt_iff_lt,Small.increase.lt_iff_lt,strict.lt_iff_lt]
  induction r generalizing u v with
  | tail x =>
    obtain ⟨x,rfl⟩ := h.2 _ (List.mem_singleton_self _)
    cases h.1 with
    | tail e =>
      cases k.1 with
      | tail f =>
        have l := old_valid c m a
        have g := old_valid c M b
        simp only [R5Z.ChargeLabel.promote,R5Z.ChargeLabel.sized,(Table.compressed l (c.read x).1 e).1.rebuild,
          (Table.compressed g (c.read x).1 f).1.rebuild]
        apply ((Across.change e).reverse.compose (Across.change f)).sub
        rintro i j ⟨_,q,r⟩
        obtain ⟨b₁,d⟩ := old_lookup.mp ((Table.lookup l.order).mp q)
        exact (old i b₁).trans (c.toCorrect.tag_inj (d.trans (old_lookup.mp ((Table.lookup g.order).mp r)).2.symm))
  | node x r t ih jh =>
    obtain ⟨i,_,_,rfl,e,h₁,h₂⟩ := h.split
    obtain ⟨j,_,_,rfl,f,k₁,k₂⟩ := k.split
    obtain ⟨l,d,g⟩ := s i x ((Table.lookup o).mp e)
    obtain rfl : l = j := Option.some.inj (((Table.lookup p).mpr g).symm.trans f)
    cases w with
    | tree w₁ w₂ _ _ =>
      cases z with
      | tree z₁ z₂ _ _ =>
        rw [tree_eq,tree_eq]
        exact R5ZRaiseJointY.across_put (R5ZRaiseJointY.across_prefix inc d
          (ih h₁ k₁ w₁ z₁) w₁.spec.1 z₁.spec.1) (jh h₂ k₂ w₂ z₂)

theorem link (c : C.Ready N) (old : ∀ i < m, π i = i) (strict : StrictMono π)
    (o : a.Pairwise (· < ·)) (p : b.Pairwise (· < ·)) (s : Slots m M a b π)
    (h : Link C N m a r x) (k : Link C N M b r y) :
    C.rename (relabel C π) x = some y := by
  obtain ⟨_,h,w,i⟩ := h
  obtain ⟨_,k,z,j⟩ := k
  have g := across c old strict o p s h k w z
  obtain ⟨_,e,_,_,u⟩ := c.toCorrect.place w le_rfl
  obtain ⟨_,f,_,_,v⟩ := c.toCorrect.place z le_rfl
  rw [Option.some.inj ((i _ le_rfl).symm.trans e),Option.some.inj ((j _ le_rfl).symm.trans f)]
  unfold Codec.Encoded at u v
  rw [w.written] at u
  rw [z.written] at v
  apply c.toCorrect.apply_rename
  apply ((u.reverse.compose g).compose v).sub
  rintro _ _ ⟨_,⟨_,rfl,rfl⟩,rfl⟩
  exact tag c.toCorrect _ _
end R5ZTipExtend
