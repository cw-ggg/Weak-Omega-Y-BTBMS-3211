import R5ZHZYTraceLocal

/-! 只在外层有界可定义的类上取最早分歧。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZHZYTrace
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5HighFuse
open OneY.PairPTO.ACA.Second BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {r : ℕ}
  {Γ : Set (X → U)}

abbrev Readable (T : Tab H r) := ∀ {Y : Type} {Δ : Set (Y → U)} (i : Fin r)
  {q : Y → O H} {x : Y → Old V}, Term Δ (mark ∘ q) → Term Δ (old ∘ x) →
    Def V Δ (fun y => T i (q y) (x y))

theorem external {T : Tab H r} (a : Readable T) : External (spread T) := by
  intro i Y Δ s x d e
  refine exOrd ?_
  intro Z Θ π m q t
  exact (eq_old_def (x := obj H ∘ q) (y := fun z => s (π z) 0) t (m.term (d 0))).and
    (a i t (m.term e))

abbrev params (Γ : Set (X → U)) := {t | Term Γ t}

theorem forget {P : X → Prop} (d : Bare.Endpoint.Local.Def H (params Γ) P) : Def V Γ P :=
  d.forget.comp id (fun _ h => h)

theorem least {P : Fin r → O H → Prop} (d : ∀ i, Def V {mark} (P i))
    (ne : ∃ i q, P i q) : ∃ i q, P i q ∧ ∀ j y, atTime j y < atTime i q → ¬ P j y := by
  let S := {i | ∃ q, P i q}
  have e : S.Nonempty := ne
  let i := wellFounded_lt.min S e
  obtain ⟨q,h,l⟩ := least_ord (d i) (wellFounded_lt.min_mem S e)
  refine ⟨i,q,h,fun j y k => ?_⟩
  replace k := Prod.Lex.lt_iff.mp k
  change j < i ∨ j = i ∧ y < q at k
  rcases k with p|⟨rfl,p⟩
  · exact fun b => wellFounded_lt.not_lt_min S (show j ∈ S from ⟨y,b⟩) p
  exact l _ p

theorem agree {T S : Tab H r} (t : Readable T) (s : Readable S)
    {i : Fin r} {q : O H} (f : Rules r) (z : Old V)
    (a : ∀ j y, atTime j y ≤ atTime i q → ∀ x, T j y x ↔ clause f z T j y x)
    (b : ∀ j y, atTime j y ≤ atTime i q → ∀ x, S j y x ↔ clause f z S j y x) :
    ∀ x, T i q x ↔ S i q x := by
  let P := fun j y => atTime j y ≤ atTime i q ∧ ¬ ∀ x, T j y x ↔ S j y x
  have d (j) : Def V {mark} (P j) := by
    have v : Term {mark} (mark (H:=H)) := .inl rfl
    refine Def.and ?_ (Def.neg (allOld H ?_))
    · exact (time_le (Γ:={mark (H:=H)}) (i:=j) (j:=i) (q:=id) (y:=fun _ => q) (.inl rfl)
        (.const H (.old (obj H q).property))).forget
    intro Y Δ π m x e
    exact (t j (q:=π) (m.term v) e).iff (s j (q:=π) (m.term v) e)
  by_contra bad
  obtain ⟨j,y,⟨l,h⟩,m⟩ := least d ⟨i,q,le_rfl,bad⟩
  apply h
  intro x
  refine (a _ _ l x).trans ((locality f z x ?_).trans (b _ _ l x).symm)
  intro u v w
  exact Classical.byContradiction fun k => m _ _ w ⟨w.le.trans l,k⟩

theorem unique {T S : Tab H r} {f : Rules r} {z : Old V} (t : Readable T) (s : Readable S)
    (a : Solves f z T) (b : Solves f z S) : T = S := by
  funext i q x
  exact propext (agree t s f z (fun j y _ => a j y) (fun j y _ => b j y) x)

namespace Job
variable (J : Job H r) {g u b : U} {i : Fin r} {q : O H}

theorem readable (g : U) : Readable (J.read g) := by
  intro Y Δ j y x t d
  exact forget (J.read_small (Γ:=params Δ) (g:=fun _ => g) (.inl (Term.const _)) _
    (Bare.Endpoint.Local.Map.refl H _) j (.inl t) (.inl d))

theorem readable_pool (u : U) : Readable (J.pool u) := by
  intro Y Δ j y x t d
  exact forget (J.pool_small (Γ:=params Δ) (u:=fun _ => u) (.inl (Term.const _)) _
    (Bare.Endpoint.Local.Map.refl H _) j (.inl t) (.inl d))

theorem pool_eq (m : Mem V g u) (p : J.Pass g i q) (x : Old V) :
    J.pool u i q x ↔ J.read g i q x := by
  constructor
  · rintro ⟨g',_,p',a⟩
    exact (agree (J.readable g') (J.readable g) J.f J.z p' p x).mp a
  exact fun a => ⟨g,m,p,a⟩

theorem step (h : J.Has u i q) (x : Old V) :
    J.pool u i q x ↔ clause J.f J.z (J.pool u) i q x := by
  obtain ⟨g,m,p⟩ := h
  refine (J.pool_eq m p x).trans ((p _ _ le_rfl x).trans (locality _ _ _ ?_).symm)
  exact fun j y l => J.pool_eq m (fun v z k => p v z (k.trans l.le))

theorem build (G : Bare.Endpoint.Gate H u b)
    (past : ∀ j y, atTime j y < atTime i q → J.Has u j y) : J.Has b i q := by
  obtain ⟨a,v,t,tr,m,row,step⟩ := G.next
  let Δ : Set (U × U → U) := {Prod.fst,Prod.snd}
  have av : Available V Δ u a := by
    rintro _ (rfl|e)
    · exact .inr ⟨u,m,fun _ => rfl⟩
    obtain rfl : _ = Prod.snd := e
    exact .inl fun _ => rfl
  have w := J.write_small (Γ:=Δ) (q:=fun _ => q) (u:=Prod.fst) (w:=Prod.snd) i
    (.const H (.old (obj H q).property)) (.inl (.inl rfl)) (.inl (.inr rfl))
  obtain ⟨g,l,d⟩ := Bare.Endpoint.Local.placement w u a b v t tr
    (fun _ h => tr _ m _ (G.safe _ h)) av row step
  have eq (j y) (e : atTime j y ≤ atTime i q) (x : Old V) :
      J.read g j y x ↔ clause J.f J.z (J.pool u) j y x := by
    constructor
    · rintro ⟨c,h,k⟩
      obtain ⟨_,j',y',_,x',k',o⟩ := (d _).mp h
      obtain ⟨rfl,rfl,rfl⟩ := J.single k k'
      exact o
    intro h
    obtain ⟨c,k⟩ := J.space j y x
    exact ⟨c.val,(d _).mpr ⟨tr _ m _ (G.safe _ (.old c.property)),j,y,e,x,k,h⟩,k⟩
  refine ⟨g,l,fun j y e x => (eq _ _ e x).trans (locality _ _ _ ?_)⟩
  intro j' y' k x'
  have s := k.trans_le e
  exact (J.step (past _ _ s) x').trans (eq _ _ s.le x').symm
end Job
end R5ZHZYTrace
