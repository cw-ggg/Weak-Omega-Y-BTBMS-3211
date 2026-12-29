import R5HighPriceRead

/-! 实际票据上的段图比较。只在每个端点要求旧前段和旧关系图。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5HighPrice
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open R5WChanges R5WPrices Classical R5WChart HeadClock HullTriangle R5WGoodPart
open BoundedDef (up)
noncomputable section
variable {U A C J : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d : ℕ} {D : R5WCode.Decoder d} [LinearOrder A] [LinearOrder C] [LinearOrder J]
  {P : R5WKeys.Parts H A J} {F : Alphabet A C} {Y : Rows H}
  (a : Audit R D P F Y) (b : Letters P F) (e : Fin (d+1))

open Bare.Endpoint.Local in
theorem comparison : BoundedDef.Def V (up {old} old) (fun z => R5WGoodPart.LE a b e z.1 z.2) := by
  let T := fun r i g => Y.active r i ∧ Exact b (partAt a (d-e.val) r i) g
  let Q := fun z : Old V × Old V => ∃ r i s j, T r i z.1 ∧ T s j z.2 ∧
    ¬Diff (bareAt a e s j) (bareAt a e r i)
  suffices p : BoundedDef.Def V (up {old} old) Q by
    refine p.congr ?_
    rintro ⟨u,v⟩
    constructor
    · rintro ⟨r,i,s,j,⟨ar,pr⟩,⟨as',ps⟩,h⟩
      let x : Y.Occ := ⟨(r,i),ar⟩
      let y : Y.Occ := ⟨(s,j),as'⟩
      exact ⟨x,y,ext_graph b (exact_code a b e x) pr,ext_graph b (exact_code a b e y) ps,
        mt (compare_word a e y x).mpr h⟩
    rintro ⟨x,y,rfl,rfl,h⟩
    exact ⟨_,_,_,_,⟨x.property,exact_code a b e x⟩,⟨y.property,exact_code a b e y⟩,
      mt (compare_word a e y x).mp h⟩
  let Δ := up (up (up (up (up {old (V:=V)} (old (V:=V))) (old (V:=V))) (nat (V:=V))) (old (V:=V))) (nat (V:=V))
  let X := ((((Old V × Old V) × Old V) × Num V) × Old V) × Num V
  let r := fun z : X => z.1.1.1.2
  let i := fun z : X => z.1.1.2
  let s := fun z : X => z.1.2
  let j := fun z : X => z.2
  have tr : Term H Δ (old ∘ r) := (((Term.snd H _ _).fst _).fst _).fst _
  have ti : Term H Δ (nat ∘ i) := ((Term.snd H _ _).fst _).fst _
  have ts : Term H Δ (old ∘ s) := (Term.snd H _ _).fst _
  have tj : Term H Δ (nat ∘ j) := Term.snd H _ _
  have t : Term H {old} (old (V:=V)) := .inl rfl
  have u := code_def a b e (x:=r) (i:=i) (v:=fun z => z.1.1.1.1.1) tr ti
    (((((t.fst _).fst _).fst _).fst _).fst _)
  have v := code_def a b e (x:=s) (i:=j) (v:=fun z => z.1.1.1.1.2) ts tj
    (((((Term.snd H _ _).fst _).fst _).fst _).fst _)
  have w := earlier_def a e (x:=s) (i:=j) (y:=r) (j:=i) ts (Eval.number H tj) tr (Eval.number H ti)
  have p := Y.active_def (Γ:=Δ) (r:=r) (i:=i) (by exact (((BoundedDef.Term.snd _ _).fst _).fst _).fst _)
    (by exact ((BoundedDef.Term.snd _ _).fst _).fst _)
  have q := Y.active_def (Γ:=Δ) (r:=s) (i:=j) ((BoundedDef.Term.snd _ _).fst _) (BoundedDef.Term.snd _ _)
  have z := (p.and u.forget).and ((q.and v.forget).and w.forget.neg)
  exact ((((z.ex (BoundedDef.numbers H)).ex (BoundedDef.olds H)).ex (BoundedDef.numbers H)).ex
    (BoundedDef.olds H))

/-- 每个实际段的闭前段与严格图为旧集，图在旧部良基。 -/
def Initial := ∀ x : Y.Occ, ∃ s r : Old V,
  (∀ t, Mem (part V) t s ↔ R5WGoodPart.LE a b e t (code a b e x)) ∧
  (∀ u v, Graph.Entry (part V) r u v ↔ Mem (part V) u s ∧ Mem (part V) v s ∧
    R5WGoodPart.LE a b e u v ∧ u ≠ v) ∧ SetRank.Min (part V) s r

open OneY.PairPTO.ACA.Second.Formula in
omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem meet (H : HeadData V) (s t : Old V) :
    ∃ w, ∀ z, Mem (part V) z w ↔ Mem (part V) z s ∧ Mem (part V) z t := by
  obtain ⟨w,q⟩ := H.model.separate (bel 0 6) (.mem _ _)
    (by simp [bel,free]) (update (fun _ => s) 6 t) (fun _ _ => False)
  simp (disch := decide) only [bel,Real,update_self,update_of_ne] at q
  exact ⟨w,q⟩

theorem book (init : Initial a b e) : ∃ (G : Type) (_ : LinearOrder G)
    (L : R5WClock.LocalOrder H G) (w : Book b L),
    (∀ x, ∃ y, w.row y = a.tails x e) ∧ ∀ y, ∃ s r, L.Table y s r := by
  obtain ⟨G,ord,⟨o⟩⟩ := R5WGoodPart.order a e
  let c := code a b e ∘ o.rep
  have inj : Injective c := R5WGoodPart.inj a b e o
  have table (y : G) : ∃ s r : Old V,
      (∀ t, Mem (part V) t s ↔ Relation c t (c y)) ∧
      (∀ u v, Graph.Entry (part V) r u v ↔ Mem (part V) u s ∧ Mem (part V) v s ∧
        Relation c u v ∧ u ≠ v) ∧ SetRank.Min (part V) s r := by
    obtain ⟨s,r,p,q,m⟩ := init (o.rep y)
    simp only [relation a b e o] at p q
    exact ⟨s,r,p,q,m⟩
  have least (t : Old V) (sub : ∀ z, Mem (part V) z t → ∃ x, c x = z)
      (ne : ∃ z, Mem (part V) z t) :
      ∃ x, Mem (part V) (c x) t ∧ ∀ y, Mem (part V) (c y) t → ¬ y < x := by
    obtain ⟨z,hz⟩ := ne
    obtain ⟨y,rfl⟩ := sub z hz
    obtain ⟨s,r,p,q,m⟩ := table y
    obtain ⟨w,v⟩ := meet H s t
    obtain ⟨u,h,k⟩ := m w (fun _ a => ((v _).mp a).1)
      ⟨_,(v _).mpr ⟨(p _).mpr ⟨y,y,rfl,rfl,le_rfl⟩,hz⟩⟩
    obtain ⟨hs,ht⟩ := (v _).mp h
    obtain ⟨x,rfl⟩ := sub _ ht
    obtain ⟨i,j,ix,jy,l⟩ := (p _).mp hs
    obtain rfl := inj ix
    obtain rfl := inj jy
    refine ⟨i,ht,fun a ha g => ?_⟩
    have as' := (p _).mpr ⟨a,j,rfl,rfl,g.le.trans l⟩
    exact k _ ((v _).mpr ⟨as',ha⟩) ((q _ _).mpr ⟨as',hs,⟨a,i,rfl,rfl,g.le⟩,fun e => g.ne (inj e)⟩)
  let L : R5WClock.LocalOrder H G :=
    ⟨c,inj,(comparison a b e).congr (fun z => relation a b e o z.1 z.2),by
      intro y
      obtain ⟨s,_,p,_⟩ := table y
      exact ⟨s,fun x l => (p _).mpr ⟨x,y,rfl,rfl,l⟩⟩,least⟩
  refine ⟨G,ord,L,⟨_,row_inj a e o,o.lt,fun x => (exact_code a b e (o.rep x)).2⟩,o.onto,?_⟩
  intro y
  obtain ⟨s,r,p,q,_⟩ := table y
  exact ⟨s,r,p,q⟩

end

open BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : HeadClock.OldDef.Base}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {R : RawModel (Tests B.V)} {K n : ℕ}
  {D : R5WCode.Decoder (K+1)} {A C J : Type} [LinearOrder A] [LinearOrder J] [LinearOrder C]
  {P : R5WKeys.Parts B.H A J} {F : Alphabet A C} {T : Table R D P F K n}
  {sel : Old B.V → Prop}

theorem graphOfInitial (read : Def B.V {old} sel)
    (len : T.len = R5WKeys.lengthAt R B.H)
    (clear : ∀ x i, i < T.len x → (T.blank x i ↔ i < R5WFreeze.clear R T.names x))
    (rows : ∀ x, sel x → T.Row x) (b : Letters P F)
    (init : ∀ a : Fin (K+1), Initial (Table.actual read len clear rows).audit b a.succ) :
    ∃ z : Ranks B.H C K, (∀ x, sel x → T.ready z x) ∧
      ∀ {X : Type} {Γ : Set (X → B.U)} (x : X → Old B.V), Term Γ (old ∘ x) →
      ∀ (i : X → Num B.V), Term Γ (nat ∘ i) →
      ∀ (h : Fin (n+2)) (v : X → Lex (Aux.Keys K (O B.H))),
      (∀ a, Term Γ (fun y => mark (ofLex (v y) a))) →
        Def B.V Γ (fun y => sel (x y) ∧ i y < T.len (x y) ∧
          T.cost z (x y) (i y) = toLex (.inr (toLex (h,v y)))) := by
  choose G ord L books cover tab using fun a => book _ b _ (init a)
  obtain ⟨z,cov,ev,_⟩ := (Table.actual read len clear rows).prices books cover tab
  exact ⟨z,fun x s i l p => cov ⟨(x,i),(Table.positive_iff read len clear s i).mpr ⟨l,p⟩⟩,
    fun x u => Table.graph read len clear rows ev x u⟩

theorem priceOfInitial (read : Def B.V {old} sel)
    (len : T.len = R5WKeys.lengthAt R B.H)
    (clear : ∀ x i, i < T.len x → (T.blank x i ↔ i < R5WFreeze.clear R T.names x))
    (rows : ∀ x, sel x → T.Row x) (b : Letters P F)
    (init : ∀ a : Fin (K+1), Initial (Table.actual read len clear rows).audit b a.succ) :
    ∃ z : Ranks B.H C K, (∀ x, sel x → T.ready z x) ∧ ∀ x, sel x →
      ∀ {X : Type} {Γ : Set (X → B.U)} (i : X → Num B.V), Term Γ (fun y => (i y).val) →
      ∀ (h : Fin (n+2)) (v : X → Lex (Aux.Keys K (O B.H))),
      (∀ a, Term Γ (fun y => mark (ofLex (v y) a))) →
        Def B.V Γ (fun y => i y < T.len x ∧ T.cost z x (i y) = toLex (.inr (toLex (h,v y)))) := by
  choose G ord L books cover tab using fun a => book _ b _ (init a)
  exact Table.acquire read len clear rows books cover tab

end
end R5HighPrice
