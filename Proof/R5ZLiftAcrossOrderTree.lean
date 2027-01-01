import R5ZLiftAcrossOrderBook
/-! 尾部的正规形换名与逐树交换。三个既定执行允许各自的深度预算。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZLiftAcrossOrder
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5Z.Cantor.Named (Books heads values height mapAt mapStep)
variable {α β : Type} {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
  {x : α} {y : β} {f : α → Option β}

theorem move_on (p : C.Correct N) (q : D.Correct M) (v : ∃ a : N.point, N.raw a = x)
    (k : On N M f (leaves (C.read x).term)) (m : C.move D f x = some y) :
    (∃ b : M.point, M.raw b = y) ∧
    Across (fun z t => z ∈ leaves (C.read x).term ∧ f z = some t) (C.read x).term (D.read y).term := by
  obtain ⟨a,rfl⟩ := v
  obtain ⟨w,g,rfl⟩ := Option.map_eq_some_iff.mp m
  have u : Increasing N.score M.score (fun z t => z ∈ leaves (C.read (N.raw a)).term ∧ f z = some t) := by
    refine ⟨fun {_ _} i _ => k.target i.1 i.2,?_⟩
    rintro i j s t ⟨hi,e⟩ ⟨hj,l⟩
    refine ⟨fun h => k.lt _ hi _ hj h _ _ e l,fun h => ?_⟩
    rcases lt_trichotomy (N.score i) (N.score j) with d|d|d
    · exact d
    · obtain rfl := N.identify _ _ (k.values _ hi).1 d
      obtain rfl := Option.some.inj (e.symm.trans l)
      exact (lt_irrefl _ h).elim
    exact (h.not_ge (k.lt _ hj _ hi d _ _ l e).le).elim
  have t := (Across.change g).refineGraph (F:=fun z b => z ∈ leaves (C.read (N.raw a)).term ∧
    f z = some b) (fun _ i _ e => ⟨i,e⟩)
  have n := t.lawful u (p.read a).1
  obtain ⟨b,h,_⟩ := q.write _ n
  exact ⟨⟨_,h.symm⟩,by rw [q.fixed_write n];exact t⟩

theorem tagged_on {xs : List α} (p : C.Correct N) (q : D.Correct M) (m : Tagged C xs) :
    On N M (C.moveSmall D) xs := by
  constructor
  · intro z k
    obtain ⟨i,rfl⟩ := m z k
    exact ⟨by rw [Fixed,p.tag,Small.epsilon],_,p.move_tag D i,by rw [Fixed,q.tag,Small.epsilon]⟩
  intro z k t l h a b e g
  obtain ⟨i,rfl⟩ := m z k
  obtain ⟨j,rfl⟩ := m t l
  rw [p.move_tag] at e g
  rw [← Option.some.inj e,← Option.some.inj g,q.tag,q.tag]
  rwa [p.tag,p.tag] at h

theorem tail_square {k : α → Option α} {l : β → Option β} {u : α} {v : β}
    (p : C.Correct N) (q : D.Correct M) (a : ∃ z : N.point, N.raw z = x)
    (b : Tagged C (leaves (C.read x).term)) (s : On N N k (leaves (C.read x).term))
    (t : On M M l (leaves (D.read y).term))
    (tag : ∀ z w, k z = some w → ∃ i, w = C.tag i)
    (comm : ∀ z ∈ leaves (C.read x).term, (k z).bind (C.moveSmall D) = (C.moveSmall D z).bind l)
    (i : C.rename k x = some u) (j : C.changeSmall D x = some y) (o : D.rename l y = some v) :
    N.score u < Small.limit ∧ C.changeSmall D u = some v := by
  obtain ⟨⟨z,rfl⟩,r⟩ := move_on p p a s i
  obtain ⟨m,d⟩ := move_on p q a (tagged_on p q b) j
  obtain ⟨⟨w,rfl⟩,g⟩ := move_on q q m t o
  constructor
  · rw [N.read]
    apply (p.safe _).mpr
    intro h n
    obtain ⟨x',_,_,e⟩ := r.reverse.each n
    obtain ⟨h',rfl⟩ := tag x' h e
    exact ⟨_,rfl,p.index h'⟩
  apply q.apply_move
  apply (r.reverse.compose (d.compose g)).sub
  rintro _ _ ⟨z,⟨n,e⟩,y',⟨_,a'⟩,_,b'⟩
  simpa only [e,a',Option.bind_some,b'] using comm z n

/-- 给出左、上、右三条边，得到下边及重标后逐头、逐尾性质。 -/
theorem tree_square {s u : Named α α} {t v : Named β β} {n m : ℕ}
    {h k : α → Option α} {j l : β → Option β} {g : α → Option β} {P V : α → Prop}
    (a : mapAt h k n s = some u) (b : mapAt f g n s = some t) (c : mapAt j l m t = some v)
    (hi : ∀ x ∈ heads s, ∀ y ∈ heads t, ∀ z r, h x = some z → f x = some y → j y = some r →
      P z ∧ f z = some r)
    (lo : ∀ x ∈ values s, ∀ y ∈ values t, ∀ z r, k x = some z → g x = some y → l y = some r →
      V z ∧ g z = some r) :
    mapAt f g n u = some v ∧ height u ≤ n ∧ height v = height u ∧
      (∀ z ∈ heads u, P z) ∧ ∀ z ∈ values u, V z := by
  induction n generalizing s u t v m with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | zero => contradiction
    | succ m =>
      cases s with
      | tail x =>
        change (k x).map Named.tail = some u at a
        change (g x).map Named.tail = some t at b
        obtain ⟨z,d,rfl⟩ := Option.map_eq_some_iff.mp a
        obtain ⟨y,e,rfl⟩ := Option.map_eq_some_iff.mp b
        change (l y).map Named.tail = some v at c
        obtain ⟨r,o,rfl⟩ := Option.map_eq_some_iff.mp c
        obtain ⟨w,i⟩ := lo _ List.mem_cons_self _ List.mem_cons_self _ _ d e o
        refine ⟨?_,Nat.succ_le_succ (Nat.zero_le _),rfl,?_,?_⟩
        · exact Option.map_eq_some_iff.mpr ⟨_,i,rfl⟩
        · exact fun _ h' => (List.not_mem_nil h').elim
        exact fun _ h' => (List.mem_singleton.mp h').symm ▸ w
      | node x s₁ s₂ =>
        change mapStep h k (mapAt h k n) (.node x s₁ s₂) = some u at a
        change mapStep f g (mapAt f g n) (.node x s₁ s₂) = some t at b
        simp only [mapStep,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at a b
        obtain ⟨z,d,u₁,a₁,u₂,a₂,rfl⟩ := a
        obtain ⟨y,e,t₁,b₁,t₂,b₂,rfl⟩ := b
        change mapStep j l (mapAt j l m) (.node y t₁ t₂) = some v at c
        simp only [mapStep,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at c
        obtain ⟨r,o,v₁,c₁,v₂,c₂,rfl⟩ := c
        obtain ⟨w,i⟩ := hi _ List.mem_cons_self _ List.mem_cons_self _ _ d e o
        obtain ⟨i₁,p₁,q₁,r₁,w₁⟩ := ih a₁ b₁ c₁
          (fun _ X _ Y => hi _ (.tail _ (List.mem_append_left _ X)) _ (.tail _ (List.mem_append_left _ Y)))
          (fun _ X _ Y => lo _ (List.mem_append_left _ X) _ (List.mem_append_left _ Y))
        obtain ⟨i₂,p₂,q₂,r₂,w₂⟩ := ih a₂ b₂ c₂
          (fun _ X _ Y => hi _ (.tail _ (List.mem_append_right _ X)) _ (.tail _ (List.mem_append_right _ Y)))
          (fun _ X _ Y => lo _ (List.mem_append_right _ X) _ (List.mem_append_right _ Y))
        refine ⟨?_,Nat.succ_le_succ (max_le p₁ p₂),congrArg Nat.succ (congrArg₂ Nat.max q₁ q₂),
          List.forall_mem_cons.mpr ⟨w,List.forall_mem_append.mpr ⟨r₁,r₂⟩⟩,
          List.forall_mem_append.mpr ⟨w₁,w₂⟩⟩
        change mapStep f g (mapAt f g n) (.node z u₁ u₂) = _
        rw [mapStep,i,i₁,i₂]
        rfl

end R5ZLiftAcrossOrder
