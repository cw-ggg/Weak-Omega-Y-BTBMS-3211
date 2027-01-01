import R5ZHZYTraceGraph

/-! 程序扩张不改变旧部的成员语言。仅为取迹和可数收集临时使用具名背景。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZHZYTrace
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5HighFuse
open OneY.PairPTO.ACA.Second TestExtension
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {r : ℕ}
  {T : Tab H r} {f : Rules r} {z : Old V}

namespace Job
variable (J : Job H r) (K : HeadData (extend H))

def rename : Job K r := ⟨⟨J.names.tag,J.names.inj⟩,J.f,J.z⟩

def back (K : HeadData (extend H)) (q : O K) : O H := asOrd H (obj (V:=extend H) K q) (ord (V:=extend H) K q)

theorem same (g : U) : spread ((J.rename K).read g) = spread (J.read g) := by
  funext i s x
  apply propext
  constructor
  · rintro ⟨q,h,b⟩
    exact ⟨back K q,h,b⟩
  rintro ⟨q,h,b⟩
  exact ⟨asOrd K (obj (V:=V) H q) (ord (V:=V) H q),h,b⟩

theorem transport (g : U) (sol : Solves J.f J.z (J.read g)) :
    Solves (J.rename K).f (J.rename K).z ((J.rename K).read g) := by
  intro i q x
  have e := sol i (back K q) x
  unfold clause at e ⊢
  rw [J.same K g]
  exact e

theorem language (g : U) {P : Old V → Prop} (p : Expressed (J.read g) P) :
    Expressed ((J.rename K).read g) P := by
  obtain ⟨n,h,s,w⟩ := p
  refine ⟨n,h,s,fun x => ?_⟩
  rw [J.same K g]
  exact w x
end Job

structure Run (f : Rules r) (z : Old V) (T : Tab H r) : Prop where
  readable : Readable T
  solves : Solves f z T
  stored : ∀ names : Labels V r, ∃ g, (Job.mk names f z (H:=H)).Encodes g T
  trace : ∀ {P}, Expressed T P → ∀ a, Trace a P
  graph : ∀ {P}, Expressed T (Pairs H P) → ∀ {d : Num V → Old V},
    (∀ n y, P n y ↔ d n = y) → R5WDescent.Admissible H d

theorem ground (M : Bare.Ground V) {T : Tab M.toHeadData r} (t : Readable T)
    (s : Solves f z T) : Run f z T := by
  let H := M.toHeadData
  obtain ⟨K,k⟩ := Bare.named H
  have w : K.omega = H.omega := (H.nameOmega _).mp ((K.nameOmega _).mpr rfl)
  have h : K.height = H.height := (H.nameHeight _).mp ((K.nameHeight _).mpr rfl)
  let B : Base K := ⟨k,M.hc,M.vl,by rw [w,h]; exact M.no⟩
  obtain ⟨n⟩ := labels H r
  let J : Job H r := ⟨n,f,z⟩
  obtain ⟨g,e⟩ := J.store t
  obtain rfl := J.decode e
  have u : Readable ((J.rename K).read g) := (J.rename K).readable g
  have v := J.transport K g s
  refine ⟨t,s,fun a => (Job.mk a f z (H:=H)).store t,?_,?_⟩
  · intro P p a
    exact trace B u v (J.language K g p) a
  intro P p d eq
  have hp : Expressed ((J.rename K).read g) (Pairs K P) := J.language K g p
  obtain ⟨b,l,y⟩ := sequence B u v hp (d:=d) eq
  have wo : NatPlus.wObj K = NatPlus.wObj H := Subtype.ext w
  rw [wo] at l
  exact ⟨b,l,y⟩

theorem finite_blocks (M : Bare.Ground V) (g : Bare.Global M.toHeadData (r+1))
    (f : Rules r) (z : Old V) : ∃! T : Tab M.toHeadData r, Run f z T := by
  obtain ⟨T,t,s⟩ := recursion g f z
  exact ⟨T,ground M t s,fun _ v => unique v.readable t v.solves s⟩
end R5ZHZYTrace
