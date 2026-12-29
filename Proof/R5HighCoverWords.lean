import R5HighCoverBase

/-! 活动域只需在每个旧集上可读。段图用实际出现去重，非标准长度仍按内部数处理。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5HighCover
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open R5WChanges R5WPrices Classical R5WChart HeadClock HullTriangle R5WGoodPart
open R5WFreeze R5WArrivals R5WDescent
open BoundedDef (up)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A C J : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d : ℕ} {D : R5WCode.Decoder d} [LinearOrder A] [LinearOrder C] [LinearOrder J]
  {P : R5WKeys.Parts H A J} {F : Alphabet A C} {Y : Rows H}
  (B : R5HighFuse.Base H) (a : Audit R D P F Y) (b : Letters P F) (e : Fin (d+1))

open Bare.Endpoint.Local in
include B in
theorem comparison (active : ActiveTest Y) : Test H (up {old} old) (fun z => R5WGoodPart.LE a b e z.1 z.2) := by
  let T := fun r i g => Y.active r i ∧ Exact b (partAt a (d-e.val) r i) g
  let Q := fun z : Old V × Old V => ∃ r i s j, T r i z.1 ∧ T s j z.2 ∧
    ¬Diff (bareAt a e s j) (bareAt a e r i)
  suffices p : Test H (up {old} old) Q by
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
  have p := lift₂ (Γ:=Δ) (x:=r) (y:=i) active (((Var.snd _ _).fst _).fst _ |>.fst _)
    (((Var.snd _ _).fst _).fst _)
  have q := lift₂ (Γ:=Δ) (x:=s) (y:=j) active ((Var.snd _ _).fst _) (Var.snd _ _)
  have z := (p.and (.ofDef u)).and ((q.and (.ofDef v)).and (.ofDef w.neg))
  have c := extend B (gather B (objects H)) (objects H)
  have c₁ := extend B c (objects H)
  have c₂ := extend B c₁ (nums H)
  have c₃ := extend B c₂ (objects H)
  exact (((z.ex c₃ (nums H)).ex c₂ (objects H)).ex c₁ (nums H)).ex c (objects H)

include B in
theorem bounds (sm : SmallLetters a b e) (z : Y.Occ) :
    ∃ s : Old V, ∀ w : Y.Occ, ¬ Diff (a.tails z e) (a.tails w e) → Mem (part V) (code a b e w) s := by
  have q : ∃ u : Old V, ∀ d, Used a e d → ↑d ≤ a.tails z e R.zero → Mem (part V) (b.code d) u := by
    cases p : a.tails z e R.zero using WithBot.recBotCoe with
    | bot => exact ⟨NatPlus.wObj H,fun _ _ l => (WithBot.not_coe_le_bot _ l).elim⟩
    | coe c =>
      obtain ⟨u,r⟩ := sm c ⟨z,_,p⟩
      exact ⟨u,fun d h l => r d h (WithBot.coe_le_coe.mp l)⟩
  obtain ⟨u,mu⟩ := q
  obtain ⟨s,r⟩ := finite_bound B u
  refine ⟨s,fun w l => r _ _ (domain a b e w) ?_⟩
  intro x y t
  obtain ⟨i,rfl,_⟩ := NameCode.pos_mem H _ ((domain a b e w).domain t)
  obtain ⟨d,f,rfl⟩ := ((exact_code a b e w).2 i y).mp t
  refine mu d ⟨w,_,f⟩ ?_
  rw [← f]
  exact (anti a e w (R5WBlocks.zero_le R _)).trans (le_of_not_gt fun h =>
    l ⟨R.zero,fun j hj => ((R5WBlocks.zero_le R j).not_gt hj).elim,h⟩)

variable {Q : Raw (Tests V)}
open Bare.Endpoint.Local in
theorem extract (h : letI := numOrder H; KeyDecode.Numbers Q)
    (w : Num V → Y.Occ) (ad : Admissible H (code a b e ∘ w))
    (lt : ∀ i j, smallLt H i j → Diff (a.tails (w j) e) (a.tails (w i) e)) :
    ∃ v, Admissible H (b.code ∘ v) ∧ (∀ i j, smallLt H i j → v j < v i) ∧ ∀ i, Used a e (v i) := by
  let L := length a e ∘ w
  let f := fun i => item a b e (w i)
  obtain ⟨u,p⟩ := R5WLimits.value_set ad
  obtain ⟨s,m⟩ := R5WRead.values H u
  have inside (i j) (l : smallLt H j (L i)) : Mem (part V) (f i j) s :=
    m _ _ _ ((p _).mpr ⟨i,rfl⟩) (item_spec a b e (w i) l).1
  have sq := R5HighRoot.restrict (P := Eq) (Safe.eq_old_def (x := Prod.fst) (y := Prod.snd)
    ((show Term H {old} (old (V := V)) from .inl rfl).fst _) (Term.snd H _ _))
  obtain ⟨g,same⟩ := sq s
  have eq (i k j) (l : smallLt H j (L i)) (r : smallLt H j (L k)) :
      Graph.Entry (part V) g (f i j) (f k j) ↔ decode b (f i j) = decode b (f k j) := by
    rw [same,and_iff_right (inside _ _ l),and_iff_right (inside _ _ r)]
    obtain ⟨c,_,t⟩ := (item_spec a b e (w i) l).2.2
    obtain ⟨d,_,v⟩ := (item_spec a b e (w k) r).2.2
    change b.code c = f i j at t
    change b.code d = f k j at v
    rw [← t,← v,decode_code,decode_code,WithBot.coe_eq_coe,b.inj.eq_iff]
  let T : R5WRead.Rows H (WithBot C) := ⟨_,ad,L,f,fun i => domain a b e (w i),
    fun i _ l => (item_spec a b e (w i) l).1,decode b,g,eq⟩
  have value (i j) (l : smallLt H j (L i)) : T.val i j = a.tails (w i) e j :=
    (item_spec a b e (w i) l).2.1
  have valid (i j) : a.tails (w i) e j ≠ ⊥ ↔ smallLt H j (L i) :=
    ((length_exists a e (w i)).choose_spec j).trans (R5WKeys.num_order a.names _ _ R.less).symm
  have wk : T.Weak := by
    intro i j k r l
    have g : smallLt H j (L i) := by letI := numOrder H;exact lt_of_le_of_lt r l
    rw [value _ _ l,value _ _ g]
    exact anti a e _ (le_of_not_gt fun d => (show ¬smallLt H k j from by letI := numOrder H;exact not_lt_of_ge r) ((R5WKeys.num_order a.names _ _ R.less).mpr d))
  have diff (i j) (l : smallLt H i j) : T.Earlier j i := by
    obtain ⟨k,q,v⟩ := lt i j l
    have t := (valid i k).mp (ne_bot_of_gt v)
    refine ⟨k,t,fun m r => ?_,fun s => ?_⟩
    · have u := q m ((R5WKeys.num_order a.names _ _ R.less).mp r)
      have g : smallLt H m (L i) := by letI := numOrder H; exact lt_trans r t
      have d := (valid j m).mp (by rw [u];exact (valid i m).mpr g)
      exact ⟨g,d,(value _ _ g).trans (u.symm.trans (value _ _ d).symm)⟩
    rw [value _ _ s,value _ _ t];exact v
  obtain ⟨v,idv,dec,used⟩ := T.extract a.names h wk diff
  have occurs (i) : ∃ c, Used a e c ∧ b.code c = v i := by
    obtain ⟨j,k,r,t⟩ := used i
    rw [← t]; exact (item_spec a b e (w j) r).2.2
  choose z aZ bZ using occurs
  refine ⟨z,by rw [show b.code ∘ z = v from funext bZ];exact idv,?_,aZ⟩
  intro i j l
  have p' : decode b (v j) < decode b (v i) := dec l
  rwa [← bZ,← bZ,decode_code,decode_code,WithBot.coe_lt_coe] at p'
end
end R5HighCover
