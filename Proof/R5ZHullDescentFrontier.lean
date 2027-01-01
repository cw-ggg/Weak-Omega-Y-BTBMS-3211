import R5ZHullDescentCut

namespace R5ZHullDescent
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipDepth
set_option maxHeartbeats 2000000
variable {X Z Y' : Type} {A : LiftRun X} {D : LiftRun Z} {F : Face X}
  {N : Names X} {V W : X → Prop} {x z : X} {n : ℕ} {P : Machine X Y'}

/-- 到首次稳定头为止不读取任何稳定体，不要求机器在全域封闭。 -/
theorem seek_iff (a : Lift A D F.Fin) (v : F.Fin x) (l : A.budget x < n) :
    z ∈ seek A P n x ↔ First A P x z := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    change z ∈ (if A.stable x then [x] else (children A P x).flatMap (seek A P n)) ↔ _
    cases t : A.stable x with
    | true =>
      simp only [if_true,List.mem_singleton]
      constructor
      · rintro rfl; exact .stop t
      intro j
      cases j with
      | stop => rfl
      | more s => simp [t] at s
    | false =>
      simp only [Bool.false_eq_true,if_false,List.mem_flatMap]
      obtain ⟨b,w,e⟩ := a.drop.raise _ v t
      have sub {h : X} (m : h ∈ children A P x) : z ∈ seek A P n h ↔ First A P h z := by
        rw [raised t e] at m
        obtain ⟨u,k⟩ := a.drop.drop _ v t _ _ e _ ((a.mem v t e h).mp m)
        exact ih u (by omega)
      constructor
      · rintro ⟨_,m,j⟩; exact .more t m ((sub m).mp j)
      intro j
      cases j with
      | stop s => simp [t] at s
      | more _ m f => exact ⟨_,m,(sub m).mpr f⟩

theorem frontier_iff (a : Lift A D F.Fin) (v : F.Fin x) :
    z ∈ frontier A P x ↔ First A P x z := seek_iff a v (Nat.lt_succ_self _)

theorem extend_layer (inc : ∀ h, V h → W h) (i : A.Layer F V n x) : A.Layer F W n x := by
  induction n generalizing x with
  | zero => exact layer_zero.mpr (inc _ (layer_zero.mp i))
  | succ n ih =>
    rcases layer_succ.mp i with h|⟨v,t,b,w,e,k⟩
    · exact Layer.of_mem (inc _ h)
    exact layer_succ.mpr (.inr ⟨v,t,b,w,e,fun _ m => ih (k _ m)⟩)

variable [LinearOrder X] (a : Lift A D F.Fin) (b : Basis A F N V)
include a b

theorem first (i : A.Layer F V n x) (f : First A P x z) : V z := by
  induction f generalizing n with
  | stop t => exact i.mem t
  | @more x h z t m _ ih =>
    have v := (b.level i).fin
    obtain ⟨u,w,e⟩ := a.drop.raise _ v t
    rw [raised t e] at m
    exact ih (b.calls i.next t e h ((a.mem v t e h).mp m))

theorem layer_iff (P : Machine X Y') :
    A.Layer F V n x ↔ A.Level F n x ∧ ∀ z, First A P x z → V z := by
  refine ⟨fun i => ⟨b.level i,fun _ f => first a b i f⟩,?_⟩
  rintro ⟨v,k⟩
  induction n generalizing x with
  | zero => exact Layer.of_mem (k _ (.stop (level_zero.mp v).2))
  | succ n ih =>
    cases t : A.stable x with
    | true => exact Layer.of_mem (k _ (.stop t))
    | false =>
      obtain ⟨u,w,e⟩ := a.drop.raise _ v.fin t
      refine layer_succ.mpr (.inr ⟨v.fin,t,u,w,e,?_⟩)
      intro h m
      have j : h ∈ children A P x := by rw [raised t e]; exact (a.mem v.fin t e h).mpr m
      exact ih (v.calls t e h m) (fun _ f => k _ (.more t j f))

theorem hull_iff (P : Machine X Y') :
    A.Hull F V x ↔ F.Fin x ∧ ∀ z, First A P x z → V z := by
  constructor
  · rintro ⟨_,i⟩
    exact ⟨(b.level i).fin,fun _ f => first a b i f⟩
  rintro ⟨v,k⟩
  exact ⟨_,(layer_iff a b P).mpr ⟨a.drop.level v (Nat.lt_succ_self _),k⟩⟩

theorem hull_frontier (P : Machine X Y') :
    A.Hull F V x ↔ F.Fin x ∧ ∀ z ∈ frontier A P x, V z := by
  rw [hull_iff a b P]
  exact and_congr_right fun v => forall_congr' fun _ => imp_congr (frontier_iff a v).symm Iff.rfl
end R5ZHullDescent
