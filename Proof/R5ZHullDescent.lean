import R5ZHullDescentFrontier

namespace R5ZHullDescent
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipDepth R5ZTipDescent
set_option maxHeartbeats 2000000
variable {X Z : Type} {A : LiftRun X} {D : LiftRun Z} {F : Face X}
  {N : Names X} {V W S : X → Prop} {c h x : X} {P : Machine X Z} {r s : X → Option Z}

theorem common {l : List X} (m : ∀ x ∈ l, A.Hull F V x) :
    ∃ n, ∀ x ∈ l, A.Layer F V n x := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨i,k⟩ := m _ List.mem_cons_self
    obtain ⟨j,u⟩ := ih (fun _ e => m _ (List.mem_cons_of_mem _ e))
    refine ⟨max i j,?_⟩
    intro z e
    rcases List.mem_cons.mp e with rfl|w
    · exact k.up (le_max_left _ _)
    exact (u _ w).up (le_max_right _ _)

/-- 只固定本次实际首次稳定头上的值，连失败结果也保留。 -/
theorem head_eq (a : Lift A D F.Fin) (v : F.Fin x)
    (e : ∀ z, First A P x z → r z = s z) : A.head D r x = A.head D s x := by
  induction x using (measure A.budget).wf.induction with
  | h x ih =>
    rw [a.drop.equation D r v,a.drop.equation D s v]
    cases t : A.stable x with
    | true => simp only [LiftRun.step,t,if_true,e _ (.stop t)]
    | false =>
      obtain ⟨b,w,j⟩ := a.drop.raise _ v t
      simp only [LiftRun.step,t,Bool.false_eq_true,if_false,j,Option.bind_some]
      apply act_eq
      intro h m
      obtain ⟨u,l⟩ := a.drop.drop _ v t _ _ j _ m
      have mem : h ∈ children A P x := by rw [raised t j]; exact (a.mem v t j h).mpr m
      exact ih _ l u (fun _ f => e _ (.more t mem f))

theorem unchanged (a : Lift A D F.Fin) (v : ∀ x ∈ inner P h, F.Fin x)
    (e : Agree r s (returns A P h)) :
    Agree (A.head D r) (A.head D s) (inner P h) ∧
    resolve A D P (A.head D r) h = resolve A D P (A.head D s) h := by
  suffices k : Agree (A.head D r) (A.head D s) (inner P h) from ⟨k,resolve_eq k⟩
  intro x i
  exact head_eq (P:=P) a (v _ i) (fun z f =>
    e z (List.mem_flatMap.mpr ⟨_,i,(frontier_iff a (v _ i)).mpr f⟩))

/-- 已成功的头调用到达的所有稳定端点都有表项。 -/
theorem defined (a : Lift A D F.Fin) {y : Z} {z : X} (v : F.Fin x)
    (f : First A P x z) (p : A.head D r x = some y) : ∃ w, r z = some w := by
  induction f generalizing y with
  | stop t =>
    rw [a.drop.equation D r v,LiftRun.step,if_pos t,Option.filter_eq_some_iff] at p
    exact ⟨_,p.1⟩
  | @more x h z t m _ ih =>
    obtain ⟨b,w,j⟩ := a.drop.raise _ v t
    rw [a.drop.equation D r v,LiftRun.step,if_neg (by simp [t]),j,Option.bind_some] at p
    rw [raised t j] at m
    obtain ⟨_,q⟩ := (act_data p).2 _ m
    exact ih (a.drop.drop _ v t _ _ j _ ((a.mem v t j _).mp m)).1 q

theorem extend_success (a : Lift A D F.Fin) (v : ∀ x ∈ inner P h, F.Fin x)
    (inc : ∀ z ∈ returns A P h, ∀ w, r z = some w → s z = some w) {y : Z}
    (p : resolve A D P (A.head D r) h = some y) :
    Agree (A.head D r) (A.head D s) (inner P h) ∧ resolve A D P (A.head D s) h = some y := by
  suffices e : Agree r s (returns A P h) by
    obtain ⟨j,k⟩ := unchanged a v e
    exact ⟨j,k.symm.trans p⟩
  obtain ⟨l,q,u⟩ := Option.bind_eq_some_iff.mp p
  obtain ⟨⟨log,out⟩,b,_⟩ := Option.bind_eq_some_iff.mp u
  obtain ⟨eq,g⟩ := (trace P.src P.dst (A.site.c.changeSmall D.site.c)
    (A.head D r) (A.head D s) _ _ l).log log out b
  intro z m
  obtain ⟨x,i,j⟩ := List.mem_flatMap.mp m
  have mem : x ∈ log.map Prod.fst := by rw [eq]; rw [inner,q] at i; exact i
  obtain ⟨w,k,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,d⟩ := defined a (v _ i) ((frontier_iff a (v _ i)).mp j) (g _ k)
  exact d.trans (inc _ m _ d).symm

variable [LinearOrder X]

theorem batch_iff (a : Lift A D F.Fin) (b : Basis A F N V) :
    (∃ n, ∀ x ∈ inner P h, A.Layer F V n x) ↔
      (∀ x ∈ inner P h, F.Fin x) ∧ ∀ z ∈ returns A P h, V z := by
  constructor
  · rintro ⟨_,k⟩
    refine ⟨fun _ m => (b.level (k _ m)).fin,?_⟩
    intro z m
    obtain ⟨x,i,j⟩ := List.mem_flatMap.mp m
    exact (hull_frontier a b P).mp ⟨_,k x i⟩ |>.2 z j
  rintro ⟨v,u⟩
  exact common fun x i => (hull_frontier a b P).mpr
    ⟨v x i,fun z j => u z (List.mem_flatMap.mpr ⟨_,i,j⟩)⟩

namespace Native
variable (a : Native A D F N S) (v : F.Fin c) (t : A.stable c = true)
include a v t

theorem batch (m : ∀ x ∈ inner P h, F.Fin x ∧ Below F c x) :
    ∃ n, ∀ W : X → Prop, (∀ z, U A F c z → W z) → ∀ x ∈ inner P h, A.Layer F W n x := by
  obtain ⟨n,k⟩ := common (l:=inner P h) (fun x i => a.hull_dense v t (m x i).1 (m x i).2)
  exact ⟨n,fun _ inc _ i => extend_layer inc (k _ i)⟩

/-- 对内头逐个任意合法换名，仍沿用同一层数和同一稠密界。 -/
theorem renamed (m : ∀ x ∈ inner P h, F.Fin x ∧ Below F c x) :
    ∃ n, ∀ W : X → Prop, (∀ z, U A F c z → W z) → ∀ x ∈ inner P h,
      ∀ k, On N N k (F.q.support x) → ∀ y, F.rename k x = some y → F.Fin y → A.Layer F W n y := by
  obtain ⟨n,j⟩ := a.batch v t m
  refine ⟨n,?_⟩
  intro W inc x i k o y e u
  have l := (a.basis c).level (j _ (fun _ w => w) x i)
  exact extend_layer inc (a.layer v t (a.rules.inv n x l k o y e u)
    ((a.below_rename (m x i).1 o e).mpr (m x i).2))

theorem requests (m : ∀ x ∈ inner P h, F.Fin x ∧ Below F c x) :
    ∀ z ∈ returns A P h, U A F c z := by
  obtain ⟨n,k⟩ := a.batch v t m
  exact ((batch_iff a.lift (a.basis c)).mp ⟨n,k _ (fun _ u => u)⟩).2

/-- 任意新表只须和旧表在同一域上相等。无需改变读取森林，也无需全域入口条件。 -/
theorem extend (m : ∀ x ∈ inner P h, F.Fin x ∧ Below F c x)
    (e : ∀ z, U A F c z → r z = s z) :
    Agree (A.head D r) (A.head D s) (inner P h) ∧
    resolve A D P (A.head D r) h = resolve A D P (A.head D s) h :=
  unchanged a.lift (fun _ i => (m _ i).1) (fun _ j => e _ (a.requests v t m _ j))

theorem direct (i : Entry F P c) :
    (∃ n, ∀ W : X → Prop, (∀ z, U A F c z → W z) → ∀ x ∈ inner P c, A.Layer F W n x) ∧
    (∀ z ∈ returns A P c, U A F c z) ∧
    ∀ r s : X → Option Z, (∀ z, U A F c z → r z = s z) →
      Agree (A.head D r) (A.head D s) (inner P c) ∧
      resolve A D P (A.head D r) c = resolve A D P (A.head D s) c := by
  have m : ∀ x ∈ inner P c, F.Fin x ∧ Below F c x :=
    fun _ j => ⟨(i _ j).1,a.below (i _ j).1 (i _ j).2⟩
  exact ⟨a.batch v t m,a.requests v t m,fun _ _ e => a.extend v t m e⟩
end Native
end R5ZHullDescent
