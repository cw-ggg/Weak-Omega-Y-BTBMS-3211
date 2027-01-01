import R5ZHZYLLeast
/-! 低槽内部有限字的首差抽取与旧初段坍缩。改写 GoodPartFinite、Extract、Order。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZHZYL
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HeadClock R5WDescent R5WRegister R5WChoose R5WArrivals R5WGoodPart
open Bare.Endpoint.Local R5WPrices R5WChart R5WChanges R5WFreeze
open BoundedDef (up)
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {M : Bare.Ground V} {k : ℕ}

theorem tables {G : Type} [LinearOrder G] (L : R5WClock.LocalOrder H G)
    (t : Test H (up {old} old) (fun z => L.LECode z.1 z.2)) (y : G) : ∃ s r, L.Table y s r := by
  obtain ⟨b,h⟩ := L.bound y
  obtain ⟨f,read,same⟩ := t.approx b
  have x : Term H {old} (old (V := V)) := .inl rfl
  have d := read.comp (fun z : Old V => (z,L.code y)) (Δ := {old}) (by
    rintro _ (rfl|⟨⟨j,l⟩,rfl⟩)
    · exact Term.const H (.old (L.code y).property)
    obtain rfl : j = old := l
    exact x)
  obtain ⟨s,eq⟩ := cutSet d b
  have init (z) : Mem (part V) z s ↔ L.LECode z (L.code y) := by
    have m (a : Mem (part V) z b) := same (z,L.code y) (by
      rintro _ (rfl|⟨⟨j,l⟩,rfl⟩)
      · exact h _ le_rfl
      obtain rfl : j = old := l
      exact a)
    rw [eq]
    refine ⟨fun u => (m u.1).mp u.2,fun u => ?_⟩
    have a : Mem (part V) z b := by
      obtain ⟨i,j,rfl,v,w⟩ := u
      exact h _ (L.inj v ▸ w)
    exact ⟨a,(m a).mpr u⟩
  obtain ⟨r,p⟩ := square (P := L.LTCode) (t.and (.ofDef
    (Safe.eq_old_def (x := Prod.fst) (y := Prod.snd) (x.fst _) (Term.snd H _ _)).neg)) s
  exact ⟨s,r,init,p⟩

variable {A B C : Type} [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : Nat} {D : R5WCode.Decoder n} [LinearOrder A] [LinearOrder C] [LinearOrder B]
  {F : Alphabet A C} (e : Fin (n+1)) {Q : Raw (Tests V)}
variable {Y' : Rows M.toHeadData} {P' : R5WKeys.Parts M.toHeadData A B}
  (a' : Audit R D P' F Y') (b' : Letters P' F)

theorem bounds (sm : SmallLetters a' b' e) (z : Y'.Occ) :
    ∃ s : Old V, ∀ w : Y'.Occ, ¬ Diff (a'.tails z e) (a'.tails w e) → Mem (part V) (code a' b' e w) s := by
  have q : ∃ u : Old V, ∀ d, Used a' e d → ↑d ≤ a'.tails z e R.zero → Mem (part V) (b'.code d) u := by
    cases p : a'.tails z e R.zero using WithBot.recBotCoe with
    | bot => exact ⟨NatPlus.wObj M.toHeadData,fun _ _ l => (WithBot.not_coe_le_bot _ l).elim⟩
    | coe c =>
      obtain ⟨u,r⟩ := sm c ⟨z,_,p⟩
      exact ⟨u,fun d h l => r d h (WithBot.coe_le_coe.mp l)⟩
  obtain ⟨u,mu⟩ := q
  obtain ⟨s,r⟩ := finite_bound M u
  refine ⟨s,fun w l => r _ _ (domain a' b' e w) ?_⟩
  intro x y t
  obtain ⟨i,rfl,_⟩ := NameCode.pos_mem M.toHeadData _ ((domain a' b' e w).domain t)
  obtain ⟨d,f,rfl⟩ := ((exact_code a' b' e w).2 i y).mp t
  refine mu d ⟨w,_,f⟩ ?_
  rw [← f]
  exact (anti a' e w (R5WBlocks.zero_le R _)).trans (le_of_not_gt fun h =>
    l ⟨R.zero,fun j hj => ((R5WBlocks.zero_le R j).not_gt hj).elim,h⟩)

theorem extract (h : letI := numOrder M.toHeadData; KeyDecode.Numbers Q)
    (w : Num V → Y'.Occ) (ad : Admissible M.toHeadData (code a' b' e ∘ w))
    (lt : ∀ i j, smallLt M.toHeadData i j → Diff (a'.tails (w j) e) (a'.tails (w i) e)) :
    ∃ v, Admissible M.toHeadData (b'.code ∘ v) ∧ (∀ i j, smallLt M.toHeadData i j → v j < v i) ∧ ∀ i, Used a' e (v i) := by
  let H := M.toHeadData
  let L := length a' e ∘ w
  let f := fun i => item a' b' e (w i)
  obtain ⟨u,p⟩ := R5WLimits.value_set ad
  obtain ⟨s,m⟩ := R5WRead.values H u
  have inside (i j) (l : smallLt H j (L i)) : Mem (part V) (f i j) s :=
    m _ _ _ ((p _).mpr ⟨i,rfl⟩) (item_spec a' b' e (w i) l).1
  have sq := squareLocal (H := H) (P := Eq) (Safe.eq_old_def (x := Prod.fst) (y := Prod.snd)
    ((show Term H {old} (old (V := V)) from .inl rfl).fst _) (Term.snd H _ _))
  obtain ⟨g,same⟩ := sq s
  have eq (i k j) (l : smallLt H j (L i)) (r : smallLt H j (L k)) :
      Graph.Entry (part V) g (f i j) (f k j) ↔ decode b' (f i j) = decode b' (f k j) := by
    rw [same,and_iff_right (inside _ _ l),and_iff_right (inside _ _ r)]
    obtain ⟨c,_,t⟩ := (item_spec a' b' e (w i) l).2.2
    obtain ⟨d,_,v⟩ := (item_spec a' b' e (w k) r).2.2
    change b'.code c = f i j at t
    change b'.code d = f k j at v
    rw [← t,← v,decode_code,decode_code,WithBot.coe_eq_coe,b'.inj.eq_iff]
  let T : R5WRead.Rows H (WithBot C) := ⟨_,ad,L,f,fun i => domain a' b' e (w i),
    fun i _ l => (item_spec a' b' e (w i) l).1,decode b',g,eq⟩
  have value (i j) (l : smallLt H j (L i)) : T.val i j = a'.tails (w i) e j :=
    (item_spec a' b' e (w i) l).2.1
  have valid (i j) : a'.tails (w i) e j ≠ ⊥ ↔ smallLt H j (L i) :=
    ((length_exists a' e (w i)).choose_spec j).trans (R5WKeys.num_order a'.names _ _ R.less).symm
  have wk : T.Weak := by
    intro i j k r l
    have g : smallLt H j (L i) := by letI := numOrder H;exact lt_of_le_of_lt r l
    rw [value _ _ l,value _ _ g]
    exact anti a' e _ (le_of_not_gt fun d => (show ¬smallLt H k j from by letI := numOrder H;exact not_lt_of_ge r) ((R5WKeys.num_order a'.names _ _ R.less).mpr d))
  have diff (i j) (l : smallLt H i j) : T.Earlier j i := by
    obtain ⟨k,q,v⟩ := lt i j l
    have t := (valid i k).mp (ne_bot_of_gt v)
    refine ⟨k,t,fun m r => ?_,fun s => ?_⟩
    · have u := q m ((R5WKeys.num_order a'.names _ _ R.less).mp r)
      have g : smallLt H m (L i) := by letI := numOrder H; exact lt_trans r t
      have d := (valid j m).mp (by rw [u];exact (valid i m).mpr g)
      exact ⟨g,d,(value _ _ g).trans (u.symm.trans (value _ _ d).symm)⟩
    rw [value _ _ s,value _ _ t];exact v
  obtain ⟨v,idv,dec,used⟩ := T.extract a'.names h wk diff
  have occurs (i) : ∃ c, Used a' e c ∧ b'.code c = v i := by
    obtain ⟨j,k,r,t⟩ := used i
    rw [← t]; exact (item_spec a' b' e (w j) r).2.2
  choose z aZ bZ using occurs
  refine ⟨z,by rw [show b'.code ∘ z = v from funext bZ];exact idv,?_,aZ⟩
  intro i j l
  have p' : decode b' (v j) < decode b' (v i) := dec l
  rwa [← bZ,← bZ,decode_code,decode_code,WithBot.coe_lt_coe] at p'

theorem shelf (gl : Bare.Global M.toHeadData (k+2)) (h : letI := numOrder M.toHeadData; KeyDecode.Numbers Q)
    (active : ActiveTest Y') (sm : SmallLetters a' b' e) (stop : NoLetters a' b' e) :
    ∃ G : Type, ∃ _ : LinearOrder G, ∃ s : Shelf a' b' e G,
      ∀ u v, R5WGoodPart.LE a' b' e u v ↔ s.localOrder.LECode u v := by
  obtain ⟨G,ord,o⟩ := order a' e
  obtain ⟨o⟩ := o
  let c := code a' b' e ∘ o.rep
  have t := (R5ZHZYL.le_test e a' b' gl active).congr fun z => relation a' b' e o z.1 z.2
  have bd (y : G) : ∃ s : Old V, ∀ x, x ≤ y → Mem (part V) (c x) s := by
    obtain ⟨s,q⟩ := bounds e a' b' sm (o.rep y)
    exact ⟨s,fun x l => q _ (mt (o.lt y x).mpr l.not_gt)⟩
  obtain ⟨p,pr⟩ := priority M
  have no (w : Num V → G) (r : Admissible M.toHeadData (c ∘ w))
      (d : letI := numOrder M.toHeadData; StrictAnti w) : False := by
    obtain ⟨v,u,l,y⟩ := extract e a' b' h (o.rep ∘ w) r (fun _ _ g => (o.lt ..).mp (d g))
    exact stop v u l y
  let L : R5WClock.LocalOrder M.toHeadData G := ⟨c,inj a' b' e o,t.read,bd,
    R5ZHZYL.minimum_of_no_path a'.names h _ pr (inj a' b' e o) t no⟩
  obtain ⟨f,strict,eq⟩ := R5WLogic.rank_of_tables L (tables L t)
  exact ⟨G,ord,⟨L,⟨_,row_inj a' e o,o.lt,fun x => (exact_code a' b' e (o.rep x)).2⟩,o.onto,
    ⟨f,strict,eq⟩⟩,relation a' b' e o⟩

end R5ZHZYL
