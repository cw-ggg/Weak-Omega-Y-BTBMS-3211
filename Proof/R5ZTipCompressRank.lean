import R5ZTipCompressOrder

namespace R5ZTipCompress
open R5ZTipStruct (Tip Packet collect)
variable {X : Type} {pool l : List (Tip X)} {less : Tip X → Tip X → Bool}

def rank (less : Tip X → Tip X → Bool) (pool : List (Tip X)) (a : Tip X) :=
  (pool.filter fun u => less u a).length

structure LocalOrder (less : Tip X → Tip X → Bool) (pool : List (Tip X)) : Prop where
  irrefl : ∀ a ∈ pool, less a a = false
  total : ∀ a ∈ pool, ∀ b ∈ pool, less a b ∨ a = b ∨ less b a
  trans : ∀ a ∈ pool, ∀ b ∈ pool, ∀ c ∈ pool, less a b → less b c → less a c

theorem filters {A : Type} (f g : A → Bool) (l : List A) (h : ∀ x ∈ l, f x → g x) :
    (l.filter f).length ≤ (l.filter g).length ∧
      ((∃ x ∈ l, f x = false ∧ g x) → (l.filter f).length < (l.filter g).length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨u,v⟩ := ih h.2
    have w := h.1
    simp only [List.filter_cons,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    cases e : f a <;> cases d : g a <;> simp [e,d] at w ⊢ <;> first | omega | exact ⟨u,fun x m c k => v ⟨x,m,c,k⟩⟩

namespace LocalOrder
variable (o : LocalOrder less pool) {a b : Tip X}
include o

theorem mono (h : a ∈ pool) (k : b ∈ pool) (e : less a b) : rank less pool a < rank less pool b :=
  (filters (fun x => less x a) (fun x => less x b) pool
    (fun x m g => o.trans x m a h b k g e)).2 ⟨a,h,o.irrefl _ h,e⟩

theorem lt (h : a ∈ pool) (k : b ∈ pool) : rank less pool a < rank less pool b ↔ less a b := by
  refine ⟨fun e => ?_,o.mono h k⟩
  rcases o.total a h b k with v|rfl|v
  · exact v
  · exact (lt_irrefl _ e).elim
  exact (e.not_ge (o.mono k h v).le).elim

theorem sep (s : l ⊆ pool) : Separate (rank less pool) l := by
  intro a h b k e
  rcases o.total a (s h) b (s k) with v|rfl|v
  · exact ((o.mono (s h) (s k) v).ne e).elim
  · rfl
  exact ((o.mono (s k) (s h) v).ne e.symm).elim

theorem order (s : l ⊆ pool) :
    l.Pairwise (fun a b => rank less pool a < rank less pool b) ↔
      l.Pairwise (fun a b => less a b = true) :=
  ⟨fun h => h.imp_of_mem fun i j => (o.lt (s i) (s j)).mp,
    fun h => h.imp_of_mem fun i j => (o.lt (s i) (s j)).mpr⟩

theorem atoms (s : l ⊆ pool) :
    ∃ as, alphabet (rank less pool) l = some as ∧ as.Pairwise (fun a b => less a b = true) ∧
      as.Nodup ∧ ∀ h, h ∈ as ↔ h ∈ l := by
  obtain ⟨as,e,r,c⟩ := alphabet_exists (o.sep s)
  have u := List.pairwise_map.mp r
  exact ⟨as,e,(o.order (l:=as) (fun a h => s ((c a).mp h))).mp u,
    u.imp (fun g e => g.ne (congrArg _ e)),c⟩
end LocalOrder
end R5ZTipCompress
