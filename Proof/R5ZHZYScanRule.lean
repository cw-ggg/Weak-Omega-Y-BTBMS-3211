import R5ZHZYCover
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {A : Raw (Tests V)}

/-- 由不合格名反向追踪，图的长度和证书均在旧部中量化。 -/
def backwards (L : O H → Prop) (edge : O H → O H → Prop) : R5WChoose.Rule V where
  root x := ∃ a, obj H a = x ∧ ¬L a
  step x y := ∃ a b, obj H a = y ∧ obj H b = x ∧ edge a b

def safe (A : Raw (Tests V)) (L : O H → Prop) (edge : O H → O H → Prop) (a : O H) :=
  ¬ ∃ i, (backwards L edge).Reach H A i (obj H a)

theorem safe_iff (h : letI := numOrder H; KeyDecode.Numbers A)
    (L : O H → Prop) (edge : O H → O H → Prop) (a : O H) :
    safe A L edge a ↔ L a ∧ ∀ b, edge a b → safe A L edge b := by
  letI := numOrder H
  let R := backwards L edge
  constructor
  · intro t
    refine ⟨by_contra fun n => t ⟨_,R.base h ⟨a,rfl,n⟩⟩,?_⟩
    rintro b dep ⟨i,v⟩
    exact t ⟨_,R.tick h v ⟨a,b,rfl,rfl,dep⟩⟩
  rintro ⟨q,f⟩ ⟨i,g,w,t⟩
  rcases h.pred i with rfl|⟨j,rfl⟩
  · obtain ⟨z,e,n⟩ := (w _ _ t).1 rfl
    exact n ((obj_inj H e).symm ▸ q)
  obtain ⟨_,v,z,b,e,rfl,dep⟩ := (w _ _ t).2 j rfl
  obtain rfl := obj_inj H e
  exact f b dep ⟨j,g,w,v⟩

structure Row (H : HeadData V) where
  keep : O H → Prop
  take : Old V → Prop

structure Plan (H : HeadData V) (A : Raw (Tests V)) (E K S : Type) [LinearOrder E] [LinearOrder K] where
  h : letI := numOrder H; KeyDecode.Numbers A
  D : letI := numOrder H; letI := numBot (H := H) h; Tails (Num V) (Old V)
  p : Ranking H
  slots : Slots H
  first : E
  bottom : ∀ e, first ≤ e
  raw : E → Fibre H K S

namespace Plan
variable (P : Plan H A E K S) (W : E → Row H) (e : E)

def base : Fibre H K S := { P.raw e with member := fun x =>
  (e = P.first → (P.raw e).member x) ∧ ∀ g, g < e → (W g).take x }

def initial (x : Old V) :=
  letI := numOrder H
  letI := numBot (H := H) P.h
  ∃ a, (if e = P.first then a = ↑(zero H) else (P.base W e).leastBad P.D a) ∧
    Occurs P.D P.p A (P.base W e) a x

def hit (a : O H) (x : Old V) :=
  letI := numOrder H
  letI := numBot (H := H) P.h
  Occurs P.D P.p A (P.base W e) ↑a x

theorem named {a : O H} {x : Old V} (v : P.hit W e a x) : (P.raw e).name x = ↑a := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  obtain ⟨_,d,rfl⟩ := hit_bad P.h P.p (P.base W e) _ _ P.D v
  exact (d.2.1 ⊥).2

def localOK (a : O H) := zero H < a ∧ (∀ u, u < e → (W u).keep a) ∧
  ∃ g, Issued H a g ∧ Graph.OnDomain (part V) g (NatPlus.wObj H) ∧
    ∀ x, Mother H g x → (P.raw e).name x < ↑a ∧ (∀ i b, P.slots.atSlot x i b → b < a) ∧
      (P.initial W e x ∨ ∃ b, P.hit W e b x)

def depends (a b : O H) := b < a ∧ ∃ g x, Issued H a g ∧ Mother H g x ∧
  ¬P.initial W e x ∧ P.hit W e b x

def flags := safe A (P.localOK W e) (P.depends W e)

def next : Row H := ⟨P.flags W e,fun x => P.initial W e x ∨ ∃ a, P.flags W e a ∧ P.hit W e a x⟩

theorem causal {W' : E → Row H} (agree : ∀ t, t < e → W t = W' t) :
    P.next W e = P.next W' e := by
  have baseEq : P.base W e = P.base W' e := by
    dsimp only [base]
    congr 1
    funext x
    apply propext
    exact and_congr_right fun _ => forall_congr' fun t => forall_congr' fun l => by rw [agree t l]
  have ok : P.localOK W e = P.localOK W' e := by
    funext a
    unfold localOK initial hit
    rw [baseEq]
    apply propext
    exact and_congr_right fun _ => and_congr_left' (forall_congr' fun t => forall_congr' fun l => by rw [agree t l])
  unfold next flags depends initial hit
  rw [ok,baseEq]

theorem decision (a : O H) : (P.next W e).keep a ↔ zero H < a ∧
    (∀ u, u < e → (W u).keep a) ∧ ∃ g, Issued H a g ∧ Graph.OnDomain (part V) g (NatPlus.wObj H) ∧
      ∀ x, Mother H g x → (P.next W e).take x ∧ (P.raw e).name x < ↑a ∧
        ∀ i b, P.slots.atSlot x i b → b < a := by
  change P.flags W e a ↔ _
  rw [flags,safe_iff P.h]
  constructor
  · rintro ⟨⟨pos,past,g,t,dom,m⟩,f⟩
    refine ⟨pos,past,g,t,dom,fun x u => ?_⟩
    obtain ⟨l,s,r⟩ := m x u
    refine ⟨?_,l,s⟩
    by_cases z : P.initial W e x
    · exact .inl z
    obtain ⟨b,v⟩ := r.resolve_left z
    rw [P.named W e v] at l
    exact .inr ⟨b,f b ⟨WithBot.coe_lt_coe.mp l,g,x,t,u,z,v⟩,v⟩
  rintro ⟨pos,past,g,t,dom,m⟩
  refine ⟨⟨pos,past,g,t,dom,fun x u => ?_⟩,?_⟩
  · obtain ⟨r,l,s⟩ := m x u
    exact ⟨l,s,r.imp_right (fun ⟨b,_,v⟩ => ⟨b,v⟩)⟩
  rintro b ⟨_,y,x,q,u,z,v⟩
  obtain rfl := issued_unique t q
  obtain ⟨c,k,w⟩ := (m x u).1.resolve_left z
  obtain rfl := WithBot.coe_eq_coe.mp ((P.named W e w).symm.trans (P.named W e v))
  exact k

end Plan
end
end R5ZHZYScan
