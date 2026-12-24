import R5WLatePiece

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WLate
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WDescent R5WChoose R5WArrivals R5WEarly
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {n : ℕ} {M : Thin.Model true (n+1) V} [LinearOrder E] {C : Events V E}
  {e : Old V → E} {W R : Old V → Old V → Prop} {seed : Old V → Prop}

theorem box (b x y : Old V) : Box (up {old} old) b (x,y) ↔ Mem (part V) x b ∧ Mem (part V) y b := by
  have a : Var {old} (old (V := V)) := rfl
  refine ⟨fun p => ⟨p _ (a.fst _),p _ (Var.snd _ _)⟩,?_⟩
  rintro ⟨l,r⟩ _ (rfl|⟨⟨j,h⟩,rfl⟩)
  · exact r
  obtain rfl : j = old := h
  exact l

/-- 早期失败可同时在一个层中见证。票据集不必是旧集或价格的单射。 -/
theorem reflected (names : BareRun.Named M.toHeadData) (clock : Stamped C)
    (ev : BoundedDef.Eval V {old} C.code e)
    (lt : Test M.toHeadData (up {old} old) (fun z => e z.1 < e z.2))
    (init : Test M.toHeadData {old} seed)
    (cut : ∀ i y, W i y ↔ seed y ∧ ∀ j, e j < e i → R j y)
    (rule : Stage M.toHeadData (up {old} old) (W ∘ Prod.fst) (fun z => R z.1 z.2)) :
    Test M.toHeadData (up {old} old) (fun z => R z.1 z.2) := by
  let H := M.toHeadData
  have a : Var {old} (old (V := V)) := rfl
  let Δ := up {old (V := V)} (old (V := V))
  have q : BoundedDef.Def V (up Δ old) (fun z => e z.2 < e z.1.1 ∧ ¬R z.2 z.1.2) := by
    refine BoundedDef.Def.and ?_ (BoundedDef.Def.neg ?_)
    · apply lt.read.comp (fun z : (Old V × Old V) × Old V => (z.2,z.1.1))
      rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
      · exact .inl ((a.fst _).fst _)
      obtain rfl : j = old := h
      exact BoundedDef.Term.snd _ _
    apply rule.read.comp (fun z : (Old V × Old V) × Old V => (z.2,z.1.2))
    rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
    · exact (BoundedDef.Term.snd _ _).fst _
    obtain rfl : j = old := h
    exact BoundedDef.Term.snd _ _
  have close := ((Frame.single (objects H)).extend (objects H)).reflect (objects H) q
  refine ⟨rule.read,fun u => ?_⟩
  obtain ⟨b,lv,m,⟨d,h,t⟩,k⟩ := (rule.approx.and close).get names u
  obtain ⟨s,ns⟩ := init.window b
  obtain ⟨l,f⟩ := (R5WGoodPart.squares (M := M) (P := fun i j => e i < e j) lt).restrict b
  let A : Piece H := ⟨b,s,l,d,h⟩
  have eq : A.Match e W R := by
    refine ⟨fun i j mi mj => (f i j).trans ((and_iff_right mi).trans (and_iff_right mj)),?_,
      fun i y mi my => t (i,y) ((box b i y).mpr ⟨mi,my⟩)⟩
    intro i y mi my
    rw [cut]
    refine and_congr (ns _ my).symm ⟨fun p j _ => p j,?_⟩
    intro p j v
    by_contra no
    obtain ⟨z,mz,l,r⟩ := k (i,y) ((box b i y).mpr ⟨mi,my⟩) ⟨j,v,no⟩
    exact r (p z mz l)
  have ok := Piece.complete clock ev eq rule.read
  refine ⟨_,A.read_def,?_⟩
  rintro ⟨i,y⟩ j
  obtain ⟨mi,my⟩ := (box u i y).mp j
  have p : Mem (part V) i A.b := lv.tr _ m _ mi
  have r : Mem (part V) y A.b := lv.tr _ m _ my
  have w (z) (v : A.Valid z i) := Piece.sound eq clock ev rule.read z i p v i p
    (fun g => ((eq.lt _ _ p p).mp g).false) y r
  obtain ⟨z,v⟩ := ok i p
  exact ⟨fun ⟨q,a,o⟩ => (w q a).mp o,fun o => ⟨z,v,(w z v).mpr o⟩⟩
end R5WLate
