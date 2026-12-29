import R5HighRootSlice

/-! 跨层零名仍全是数码。其整池和比较图可在旧部直接分离，故无须先有整表程序。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5HighRoot
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R4Forest R5WDescent R5WInternal R5WCode R5WBranches R5WFreeze R5WSeed
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open Bare.Endpoint.Local
open BoundedDef (up)
noncomputable section
variable {U K : Type} {V : ℕ → U → U → Prop} {H : HeadData V} [LinearOrder K]

theorem separate {P : Old V → Prop} (d : Def H {old} P) (b : Old V) :
    ∃ c, ∀ x, Mem (part V) x c ↔ Mem (part V) x b ∧ P x := by
  obtain ⟨q,m,e,t,v⟩ := d
  have k : Bare.Endpoint.Inside.Def (part V) {id} P := by
    refine (Bare.Endpoint.Inside.matrix (H := H) (Γ := {id}) m
      (σ := fun x i => e i x) ?_).congr fun z => v z
    intro i
    rcases t i with h|⟨x,l,t⟩
    · rw [show e i = old from h]
      exact .inl ⟨id,.inl rfl,rfl⟩
    simp only [t]
    exact Bare.Endpoint.Inside.Known.const _ l
  exact k.separate H.model b

theorem restrict {P : Old V → Old V → Prop}
    (d : Def H (up {old} old) (fun z => P z.1 z.2)) (b : Old V) :
    ∃ r, ∀ x y, Graph.Entry (part V) r x y ↔ Mem (part V) x b ∧ Mem (part V) y b ∧ P x y := by
  obtain ⟨s,h⟩ := TestGraphs.product H.model b b
  have f : Def H {old} (fun z => ∃ x y, Graph.Pair (part V) z x y ∧ P x y) := by
    refine Safe.exOld _ ?_
    intro Y Δ π t x u
    refine Safe.exOld _ ?_
    intro Z Θ ρ w y l
    refine (Safe.pair_old_def (z := π ∘ ρ) ((t.trans w).term (.inl rfl)) (w.term u) l).and ?_
    apply d.comp (fun z => (x (ρ z),y z))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact l
    obtain rfl : j = old := hj
    exact w.term u
  obtain ⟨r,e⟩ := separate f s
  refine ⟨r,fun x y => ?_⟩
  constructor
  · rintro ⟨z,m,p⟩
    obtain ⟨n,_,_,q,v⟩ := (e z).mp m
    obtain ⟨_,i,_,j,k⟩ := (h _).mp n
    obtain ⟨rfl,rfl⟩ := p.injective q
    obtain ⟨rfl,rfl⟩ := p.injective k
    exact ⟨i,j,v⟩
  rintro ⟨i,j,t⟩
  obtain ⟨z,p⟩ := Image.pair H.model x y
  exact ⟨z,(e _).mpr ⟨(h _).mpr ⟨_,i,_,j,p⟩,_,_,p,t⟩,p⟩

namespace Request
variable [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {m : Nat} {D : Decoder m} {d : Num V → Num V} {A₀ : Raw (Tests V)}
  (X : Request R H D d A₀) (k : Keys V K)

theorem cut_read : Calc H {Bare.Endpoint.Local.old} X.cut := by
  apply Safe.locate
  have e := Safe.below (Safe.clear_read R X.names)
  have l : Def H (up {Bare.Endpoint.Local.old (V:=V)} nat) (fun x => smallLt H x.2 (R5WRegister.num H 1)) :=
    Def.mem (Term.snd H _ _) (Term.const H (.old (numeral H (R5WRegister.num H 1)).property))
  letI := numOrder H
  exact (e.and l).congr fun _ => lt_min_iff.symm

def zeroPool : Table (Old V) Unit K (O H) :=
  ⟨fun x => (X.raw k).member x ∧ (X.raw k).name x = ↑(zero H),
    fun _ => (), (X.raw k).key, (X.raw k).size⟩

theorem zero_load {x : Old V} (h : (X.zeroPool k).member x) :
    ∃ i f, x = numeral H i ∧ Load R H x i f := by
  obtain ⟨⟨u,r,_,c⟩,e⟩ := h
  obtain rfl : u = zero H := WithBot.coe_injective ((X.signed k c).symm.trans e)
  obtain ⟨z,y,s,t⟩ := c
  obtain ⟨_,_,rfl⟩ := t.resolve_right fun w => w.1.false
  exact ⟨_,_,rfl,R5WCrossStep.zero_load R s⟩

theorem zero_graph (key : Safe.LocalKey H k) : Nonempty (ClosedGraph V (X.zeroPool k)) ∧
    ∃ r, ∀ x y, (X.zeroPool k).member x → (X.zeroPool k).member y →
      (Graph.Entry (part V) r x y ↔ X.inputs.p.rank x ≤ X.inputs.p.rank y) := by
  have mem := (R5WCrossStep.Safe.stock R X.names X.ad).and (Safe.name R X.names X.cut_read ↑(zero H))
  obtain ⟨b,q⟩ := separate mem (NatPlus.wObj H)
  have hit (x) : Mem (part V) x b ↔ (X.zeroPool k).member x := by
    rw [q]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨i,_,rfl,_⟩ := X.zero_load k h
    exact NatPlus.mem H i
  obtain ⟨f,t⟩ := restrict (P:=fun x y => (X.raw k).key y < (X.raw k).key x)
    (Safe.key key X.cut_read) b
  refine ⟨⟨b,f,hit,fun x y => (t x y).trans (and_congr (hit _) (and_congr (hit _) Iff.rfl))⟩,?_⟩
  obtain ⟨p⟩ := R5WCrossSize.on_numbers R X.names X.cost (P:=(X.zeroPool k).member)
    (by intro x h; obtain ⟨i,_,e,_⟩ := X.zero_load k h; exact ⟨i,e⟩)
  obtain ⟨r,v⟩ := p.square H hit
  have eq (x) (h : (X.zeroPool k).member x) : X.inputs.p.rank x = X.r.rank x := by
    obtain ⟨i,g,rfl,l⟩ := X.zero_load k h
    have s : X.inputs.p.size (numeral H i) = X.r.size (numeral H i) :=
      (R5WCrossSize.rank_at R X.names X.r l).trans (X.cost i).1.symm
    unfold Ranking.rank
    rw [s]
    rfl
  refine ⟨r,fun x y h l => ?_⟩
  rw [v,eq x h,eq y l,and_iff_right h,and_iff_right l]

/-- 这里的最小性在跨层零名全纤维中成立。 -/
theorem zero_best {I J : Type} [LinearOrder I] [LinearOrder J]
    {ord : R5WKeys.TextOrder R H I} {s : R5WKeys.Parts H I J}
    (ch : R5WKeys.Checked R D) (cp : R5WKeys.Complete R ord s) (rd : R5WKeys.Reads R s k)
    (key : Safe.LocalKey H k) :
    let F := X.raw k
    let P := X.inputs
    letI := numOrder H
    letI := numBot (H:=H) P.h
    ∃ v, Best F P.D P.p.rank ↑(zero H) v := by
  obtain ⟨⟨w⟩,r,p⟩ := X.zero_graph k key
  obtain ⟨v,c⟩ := X.candidate k ch cp rd
  have names := X.names
  intro F P
  letI := numOrder H
  letI := numBot (H:=H) P.h
  obtain ⟨u,b⟩ := R5HighRoot.pick w names P.h P.p r p P.D P.adm
    ⟨v,c.1,fun i => ⟨c.2.1 i,rfl⟩,c.2.2⟩
  refine ⟨u,⟨b.valid.1,fun i => (b.valid.2.1 i).1,b.valid.2.2⟩,?_⟩
  rintro i x ⟨d,h,e⟩ below
  exact b.min i _ ⟨d,⟨h.1,fun j => ⟨h.2.1 j,rfl⟩,h.2.2⟩,e⟩ below
end Request
end
end R5HighRoot
