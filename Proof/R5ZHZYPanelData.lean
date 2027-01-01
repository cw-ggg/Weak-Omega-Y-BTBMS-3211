import R5ZHZYPanelStep
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace R5ZHZYPanel
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function HeadClock
open BoundedDef HullTriangle R5WDescent R5WChoose R5WRegister R5WFreeze R5WArrivals R5ZHZYScan
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {M : Bare.Ground V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {m b : ℕ} {d : Num V → Num V} {u : Num V → Old V}

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem rank_test {p : Ranking H} (q : Square V (fun x y => p.rank x ≤ p.rank y)) :
    Test H (up {old} old) (fun z => p.rank z.1 ≤ p.rank z.2) := by
  have t : R5WArrivals.Var {old} (old (V := V)) := rfl
  refine ⟨p.compare (x := Prod.fst) (y := Prod.snd) (.inl (t.fst _)) (.inl (R5WArrivals.Var.snd _ _)),fun b => ?_⟩
  obtain ⟨f,l⟩ := q.restrict H b
  open Bare.Endpoint.Local in
    exact ⟨_,Def.entry (Term.const H (.old f.property)) ((t.fst _).term _) (Term.snd H _ _),fun z h => by
      have a := h _ (t.fst _)
      have c := h _ (R5WArrivals.Var.snd _ _)
      rw [← Image.entry_part H f z.1 z.2,l]
      exact (and_iff_right a).trans (and_iff_right c)⟩

local notation "H₀" => M.toHeadData
variable (X : R5ZHZYScan.Input M.toHeadData R d u m b)

theorem data (q : Square V (fun x y => X.cost.rank x ≤ X.cost.rank y)) (e : X.E)
    (loc : ∀ s, Safe.ReadOn H₀ s (X.cursor e)) : Data M X.plan e := by
  let H := H₀
  let C := X.layout.events
  let B := X.plan.raw e
  have a : R5WArrivals.Var {old} (old (V := V)) := rfl
  have f : R5WRegister.Field {C.code} X.plan.raw := ⟨X.data.member,X.data.label,X.data.less⟩
  have r : Eval V {old} mark (fun x => tag (B.name x)) :=
    (f.comp (fun _ => e) (by rintro _ rfl;exact Term.const (C.code e))).name (x := id) (.inl rfl)
  refine ⟨X.names,X.adm,rank_test q,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,fun l => ⟨?_,?_⟩,?_⟩
  · apply X.data.less.comp (fun z : Old V × Old V => ((e,z.1),z.2))
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩)
    · exact Term.snd _ _
    · exact .inl (a.fst _)
    obtain rfl : j = C.code := hj
    exact Term.const (C.code e)
  · intro s
    obtain ⟨c,t,v⟩ := loc s
    refine ⟨_,Safe.converse (P := fun x y => X.k.value y (c y) < X.k.value x (c x))
      (Safe.key (R5WKeys.localKey X.names X.read) t),fun z h => ?_⟩
    rw [v _ (h _ (a.fst _)),v _ (h _ (R5WArrivals.Var.snd _ _))]; rfl
  · have w : Eval V (up {old} old) mark (fun z : Old V × Old V => tag (B.name z.2)) :=
      r.comp Prod.snd (by rintro _ rfl;exact Term.snd _ _)
    exact (w.bind (bounded H) (r.fst old)).congr fun _ => (strict_tag H).injective.eq_iff
  · intro s
    obtain ⟨c,t,v⟩ := loc s
    refine ⟨_,R5WArrivals.equal R X.names t,fun z h => ?_⟩
    rw [v _ (h _ (a.fst _)),v _ (h _ (R5WArrivals.Var.snd _ _))]; rfl
  · exact ((old_tag (a := Prod.snd) (Term.snd _ _)).bind (bounded H) (r.fst mark)).congr
      fun z => (strict_tag H).injective.eq_iff (a := B.name z.1) (b := ↑z.2)
  · intro s
    obtain ⟨c,t,v⟩ := loc s
    refine ⟨_,R5WArrivals.named R X.names t,fun z h => ?_⟩
    rw [v _ (h _ (a.fst _))]; rfl
  · have w : Eval V {old} mark (fun _ : Old V => tag l) := Eval.of_term mark_inj (Term.const _)
    exact (w.bind (bounded H) r).congr fun _ => (strict_tag H).injective.eq_iff
  · intro s
    obtain ⟨c,t,v⟩ := loc s
    refine ⟨_,Safe.name R X.names t l,fun z h => ?_⟩
    rw [v _ (h _ rfl)];rfl
  exact Safe.slot_def R X.names (x := fun z : (Old V × Num V) × O H => z.1.1)
    (i := fun z => z.1.2) (a := Prod.snd) (((a.term H).fst _).fst _)
    ((Bare.Endpoint.Local.Term.snd H _ _).fst _) (Bare.Endpoint.Local.Term.snd H _ _)
end
end R5ZHZYPanel
