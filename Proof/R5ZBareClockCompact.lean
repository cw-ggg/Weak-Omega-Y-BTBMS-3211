import R5ZBareClockFinite
/-! 只须对每个码位统一限制本步准备后的宽度。不同终止深度的有限检验可独立选取。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZBareClock
open OneY.PairPTO Ordinal
open scoped Classical
noncomputable section
attribute [local instance] wo

abbrev Stage := ℕ × Scores × (ℕ → ℕ)

def plans (w : ℕ) (D : Scores) (v : ℕ) : Set Stage :=
  {a | a.1 ≤ v ∧ Scores.Prepare 2 w D a.1 a.2.1 a.2.2}

def extend (a : Stage) (c u i j : ℕ) : Stage :=
  (a.1+(u-c),Scores.copy a.2.1 c u i j,Price.old c u ∘ a.2.2)

theorem plans_finite (w : ℕ) (D : Scores) (v : ℕ) : (plans w D v).Finite := by
  induction v with
  | zero =>
    apply (Set.finite_singleton (w,D,id)).subset
    rintro ⟨v,E,e⟩ ⟨h,a⟩
    change v ≤ 0 at h
    change Scores.Prepare 2 w D v E e at a
    cases a with
    | refl => exact rfl
    | step => omega
  | succ v ih =>
    let more := fun a : Stage => ⋃ c ∈ Set.Iic v, ⋃ u ∈ Set.Iic v, ⋃ i ∈ Set.Iio 2,
      extend a c u i '' Set.Iio (a.2.1 i c u)
    have s : (⋃ a ∈ plans w D v, more a).Finite := by
      exact ih.biUnion fun a _ => (Set.finite_Iic _).biUnion fun c _ =>
        (Set.finite_Iic _).biUnion fun u _ => (Set.finite_Iio _).biUnion fun i _ =>
          (Set.finite_Iio _).image _
    apply (s.insert (w,D,id)).subset
    rintro ⟨b,E,e⟩ ⟨h,t⟩
    change b ≤ v+1 at h
    change Scores.Prepare 2 w D b E e at t
    cases t with
    | refl => exact .inl rfl
    | @step m F f c u i j p l g k q =>
      exact .inr (Set.mem_biUnion (show (m,F,f) ∈ plans w D v from ⟨by change m ≤ v;omega,p⟩) (Set.mem_biUnion (by omega : c ≤ v)
        (Set.mem_biUnion (by omega : u ≤ v) (Set.mem_biUnion k ⟨j,q,rfl⟩))))

theorem frequent {α : Type} {s : Set α} (f : s.Finite) (t : α → Set ℕ) {u : Set ℕ}
    (h : u.Infinite) (p : ∀ x ∈ u, ∃ i ∈ s, x ∈ t i) : ∃ i ∈ s, (t i).Infinite := by
  by_contra! m
  apply h
  refine (f.biUnion (t:=t) (fun i l => ?_)).subset ?_
  · exact m i l
  intro x l
  obtain ⟨i,a,b⟩ := p x l
  exact Set.mem_biUnion a b


variable {g : domain} {m : ℕ} {b : ℕ → ℕ}

def often (g : domain) (m : ℕ) (b : ℕ → ℕ) (k w : ℕ) (D : Scores) (p : ℕ → ℕ) : Set ℕ :=
  {K | ∃ (T : Budget g m b K) (q : ℕ → ℕ), T.val.ok k w D q ∧
    ∀ i : domain, (i = g ∨ i.val < k ∧ lt i g) → q i.val = p i.val}

theorem start_often (h : ∀ K, Nonempty (Budget g m b K)) :
    ∃ p, (often g m b 0 m first p).Infinite := by
  let f := fun u : ℕ => often g m b 0 m first (fun _ => u)
  suffices ∃ i ∈ Set.Iio m, (f i).Infinite by obtain ⟨i,_,l⟩ := this;exact ⟨_,l⟩
  apply frequent (Set.finite_Iio _) f Set.infinite_univ
  intro K _
  obtain ⟨T⟩ := h K
  obtain ⟨q,t⟩ := T.val.empty
  refine ⟨q g.val,T.val.slot t g (.inl rfl),T,q,t,?_⟩
  rintro i (rfl|⟨l,_⟩)
  · rfl
  omega

def updated (g : domain) (k : ℕ) (p : ℕ → ℕ) (z : Stage × ℕ) (i : ℕ) :=
  if i = k ∧ i ≠ g.val then z.2 else z.1.2.2 (p i)

theorem more_often {k w : ℕ} {D : Scores} {p : ℕ → ℕ} (h : (often g m b k w D p).Infinite) :
    ∃ v E q e, Scores.Prepare 2 w D v E e ∧ (often g m b (k+1) v E q).Infinite ∧
      ∀ i : domain, (i = g ∨ i.val < k ∧ lt i g) → q i.val = e (p i.val) := by
  let u := b (k+1)
  let t := fun z : Stage × ℕ => often g m b (k+1) z.1.1 z.1.2.1 (updated g k p z)
  have s := (plans_finite w D u).prod (Set.finite_Iic u)
  have l := h.sdiff (Set.finite_Iic k)
  suffices ∃ z ∈ plans w D u ×ˢ Set.Iic u, (t z).Infinite by
    obtain ⟨z,hz,d⟩ := this
    refine ⟨_,_,_,_,hz.1.2,d,?_⟩
    rintro i (rfl|⟨a,_⟩)
    · simp [updated]
    simp [updated,a.ne]
  apply frequent s t l
  rintro K ⟨⟨T,q,a,r⟩,l⟩
  obtain ⟨v,E,y,e,d,f,hf⟩ := T.val.more a (lt_of_not_ge l)
  have le : v ≤ u := T.property f
  let i := min (y k) u
  refine ⟨((v,E,e),i),⟨⟨le,d⟩,min_le_right (y k) u⟩,T,y,f,?_⟩
  intro j seen
  unfold updated
  split
  · next eq =>
    have b := (T.val.slot f j seen).le.trans le
    rw [eq.1] at b ⊢
    exact (min_eq_left b).symm
  next ne =>
    have ok : j = g ∨ j.val < k ∧ lt j g := by
      rcases seen with a|⟨a,c⟩
      · exact .inl a
      have q : j.val ≠ g.val := fun e => irrefl _ (show lt g g from Subtype.ext e ▸ c)
      exact .inr ⟨by omega,c⟩
    rw [hf j ok,r j ok]

theorem compact (h : ∀ K, Nonempty (Budget g m b K)) : Nonempty (Insert g m) := by
  refine ⟨⟨fun k w D p => (often g m b k w D p).Infinite,start_often h,?_,?_,
    fun _ _ _ _ l _ => more_often l⟩⟩
  · intro k w D p u i seen
    obtain ⟨_,T,q,a,r⟩ := Set.Infinite.nonempty u
    rw [←r i seen];exact T.val.slot a i seen
  intro k w D p u i j ik jk ij
  obtain ⟨_,T,q,a,r⟩ := Set.Infinite.nonempty u
  have ig : lt i g := jk.elim (fun e => e ▸ ij) (fun l => _root_.trans ij l.2)
  rw [←r i (.inr ⟨ik,ig⟩),←r j jk]
  exact T.val.pair a i j ik jk ij

theorem exact_test : Nonempty (Insert g m) ↔ ∃ c, ∀ K, Nonempty (Budget g m c K) := by
  refine ⟨?_,fun ⟨_,h⟩ => compact h⟩
  rintro ⟨T⟩
  let P (k : ℕ) := {a : Stage // T.ok k a.1 a.2.1 a.2.2}
  obtain ⟨p,h⟩ := T.empty
  let step (k : ℕ) (x : P k) (y : P (k+1)) := ∃ e,
    Scores.Prepare 2 x.val.1 x.val.2.1 y.val.1 y.val.2.1 e ∧
      ∀ i : domain, (i = g ∨ i.val < k ∧ lt i g) → y.val.2.2 i.val = e (x.val.2.2 i.val)
  have progress (k) (x : P k) : ∃ y : P (k+1), step k x y := by
    obtain ⟨v,E,q,e,a,b,c⟩ := T.more x.property trivial
    exact ⟨⟨(v,E,q),b⟩,e,a,c⟩
  let seq := Nat.rec (motive:=P) ⟨(m,first,p),h⟩ (fun k x => (progress k x).choose)
  have follows (k) : step k (seq k) (seq (k+1)) := (progress k (seq k)).choose_spec
  refine ⟨fun k => (seq k).val.1,fun K => ?_⟩
  let ok := fun k w D q => (seq k).val = (w,D,q)
  have src {k w D q} (t : ok k w D q) : T.ok k w D q := by
    have a := (seq k).property
    change (seq k).val = (w,D,q) at t
    rwa [t] at a
  refine ⟨⟨⟨ok,⟨p,rfl⟩,fun _ _ _ _ a => T.slot (src a),fun _ _ _ _ a => T.pair (src a),?_⟩,?_⟩⟩
  · intro k w D q t _
    obtain ⟨e,a,z⟩ := follows k
    change (seq k).val = (w,D,q) at t
    rw [t] at a z
    exact ⟨_,_,_,e,a,rfl,z⟩
  intro k w D q t
  change (seq k).val = (w,D,q) at t
  exact (congrArg Prod.fst t).ge
end
end R5ZBareClock
