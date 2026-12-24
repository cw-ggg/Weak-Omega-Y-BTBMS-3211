import R5WGoodPartFinite
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5WGoodPart
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WChanges R5WChart Classical
open HeadClock R5WRegister R5WDescent R5WPrices R5WChoose R5WArrivals
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A C B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : Nat} {D : R5WCode.Decoder n} [LinearOrder A] [LinearOrder C] [LinearOrder B]
  {P : R5WKeys.Parts H A B} {F : Alphabet A C} {Y : Rows H}
  {x y : X → Old V} {i j k : X → Num V}
  (a : Audit R D P F Y) (b : Letters P F) (e : Fin (n+1))

def decode (y : Old V) : WithBot C := if h : ∃ c, b.code c = y then ↑h.choose else ⊥

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem decode_code (c : C) : decode b (b.code c) = ↑c := by
  have p : ∃ v, b.code v = b.code c := ⟨_,rfl⟩
  rw [decode,dif_pos p,b.inj p.choose_spec]

def item (z : Y.Occ) (j : Num V) : Old V :=
  if h : a.tails z e j ≠ ⊥ then b.code (WithBot.ne_bot_iff_exists.mp h).choose else NatPlus.wObj H

theorem item_spec (z : Y.Occ) {j : Num V} (l : smallLt H j (length a e z)) :
    At H (code a b e z) j (item a b e z j) ∧ decode b (item a b e z j) = a.tails z e j ∧
      ∃ c, Used a e c ∧ b.code c = item a b e z j := by
  have h := ((length_exists a e z).choose_spec j).mpr ((R5WKeys.num_order a.names _ _ R.less).mp l)
  have t := WithBot.ne_bot_iff_exists.mp h
  rw [item,dif_pos h,decode_code]
  exact ⟨((exact_code a b e z).2 ..).mpr ⟨_,t.choose_spec.symm,rfl⟩,t.choose_spec,
    _,⟨z,j,t.choose_spec.symm⟩,rfl⟩

variable {M : Thin.Model true (n+1) V} {Y' : Rows M.toHeadData} {P' : R5WKeys.Parts M.toHeadData A B}
  (a' : Audit R D P' F Y') (b' : Letters P' F) {Q : Raw (Tests V)}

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
  have sq := Safe.square (M := M) (P := Eq) (Safe.eq_old_def (x := Prod.fst) (y := Prod.snd)
    ((show Term H {old} (old (V := V)) from .inl rfl).fst _) (Term.snd H _ _))
  obtain ⟨g,same⟩ := sq.restrict s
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
end
end R5WGoodPart
