import R5ZHZYLShelf
/-! 在闭池与初切实选记录上逐子项核销，改写 GoodPartBlocks、Paid。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZHZYL
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HeadClock R5WDescent R5WRegister R5WChoose R5WArrivals R5WGoodPart
open BoundedDef HullTriangle R4Forest R5WFreeze R5WChanges R5WChart R5WPrices R5WGoodPart.Blocks
variable {U C K L : Type} {V : ℕ → U → U → Prop} {M : Bare.Ground V} {k : ℕ}
  {Q : Raw (Tests V)} [LinearOrder K] [LinearOrder L] [LinearOrder C]
  {use : C → Prop} {enc : C → Old V}
variable {Z' : Fibre M.toHeadData K (O M.toHeadData)} {T' : Table (Old V) Unit L (O M.toHeadData)}
  (B' : Blocks M.toHeadData Z' T' use enc)

theorem readRows (gl : Bare.Global M.toHeadData (k+2)) (names : BareRun.Named M.toHeadData) (inj : Injective enc) {v : Num V → C}
    (ad : Admissible M.toHeadData (enc ∘ v)) (valid : ∀ i, use (v i)) :
    Admissible M.toHeadData (B'.row ∘ v) := by
  let H := M.toHeadData
  let P := fun x y => ∃ c, use c ∧ enc c = x ∧ B'.row c = y
  obtain ⟨u,f⟩ := R5WLimits.value_set ad
  have t (i) : Mem (part V) (enc (v i)) u := (f _).mpr ⟨i,rfl⟩
  obtain ⟨b,h⟩ := R5ZHZYL.collectOld gl names (P := P) B'.read.read u
  have r (i) : Mem (part V) (B'.row (v i)) b := by
    obtain ⟨_,m,c,_,l,rfl⟩ := h _ (t i) ⟨_,_,valid i,rfl,rfl⟩
    rwa [← inj l]
  obtain ⟨s,q⟩ := Image.double H.model u b
  obtain ⟨w,e⟩ := PairLex.unionSet H.model s
  obtain ⟨g,d⟩ := square (P := P) B'.read w
  obtain ⟨a,p⟩ := ad
  let Q := fun x y => ∃ z, Graph.Entry (part V) a x z ∧ Graph.Entry (part V) g z y
  have eq (i y) : Q (OldInduction.old H i) y ↔ (B'.row ∘ v) i = y := by
    constructor
    · rintro ⟨z,l,m⟩
      obtain rfl := (p.2 _ _).mp l
      obtain ⟨_,_,c,_,eq',rfl⟩ := (d _ _).mp m
      exact congrArg B'.row (inj eq').symm
    rintro rfl
    exact ⟨_,(p.2 i _).mpr rfl,(d _ _).mpr ⟨(e _).mpr ⟨_,(q _).mpr (.inl rfl),t i⟩,
      (e _).mpr ⟨_,(q _).mpr (.inr rfl),r i⟩,_,valid i,rfl,rfl⟩⟩
  have sm : R5WPrices.Binary (W := part V) Q := by
    open Bare.Endpoint.Local in
      refine binary (H := H) (Safe.exOld H ?_)
    intro X Γ π m z l
    have x : Bare.Endpoint.Local.Term H {old} (old (V := V)) := .inl rfl
    exact (Safe.entry_old_def (x := Prod.fst ∘ π) (y := z) (z := fun _ => a)
      (.const _ (.old a.property)) (m.term (x.fst old)) l).and
      (Safe.entry_old_def (x := z) (y := Prod.snd ∘ π) (z := fun _ => g)
        (.const _ (.old g.property)) l (m.term (Bare.Endpoint.Local.Term.snd _ _ _)))
  obtain ⟨k,dom,z⟩ := R5WPrices.graph H.model (NatPlus.wObj H) sm (by
    intro x mx
    obtain ⟨i,rfl⟩ := NatPlus.numbers H x mx
    exact ⟨_,fun y => (eq i y).trans eq_comm⟩)
  exact ⟨k,dom,fun i y => (z _ _).trans ((and_iff_right (NatPlus.mem H i)).trans (eq i y))⟩

variable {closed picked : Old V → Prop} (pay : Payments B' closed picked)

include pay in
theorem bound (gl : Bare.Global M.toHeadData (k+2)) (names : BareRun.Named M.toHeadData)
    (bound : ∀ a : Label M.toHeadData, ∃ u : Old V, ∀ x,
      T'.member x ∨ Z'.member x ∧ Z'.name x ≤ a → Mem (part V) x u)
    (c : C) (hc : use c) : ∃ s : Old V, ∀ d, use d → d ≤ c → Mem (part V) (enc d) s := by
  let H := M.toHeadData
  letI := numOrder H
  obtain ⟨A,hA,_⟩ := names.arithmetic
  letI := numBot (H := H) hA
  let z : Num V := ⊥
  let key := B'.key
  have head (d) (m : use d) (l : d ≤ c) (p : z < B'.len d) :
      key (B'.kid d z) ≤ key (B'.kid c z) := by
    rcases l.eq_or_lt with rfl|l
    · exact le_rfl
    obtain ⟨i,_,eq,t⟩ := B'.split c d hc m l
    rcases (show z ≤ i from bot_le).eq_or_lt with rfl|r
    · exact (t p).le
    · exact (eq z r).2.2.symm.le
  obtain ⟨u,h⟩ := bound (B'.tag (B'.kid c z))
  obtain ⟨r,g⟩ := R5ZHZYL.finite_bound M u
  have rows (d) (m : use d) (l : d ≤ c) : Mem (part V) (B'.row d) r := by
    refine g _ _ (B'.dom d m) ?_
    intro x y t
    obtain ⟨i,rfl,w⟩ := NameCode.pos_mem H _ ((B'.dom d m).domain t)
    obtain rfl := (B'.dom d m).single (B'.atKid d m i w) t
    apply h
    rcases pay d m i w with ⟨_,v,_⟩|⟨_,v,q,_⟩
    · exact .inl v
    refine .inr ⟨v,q.trans_le ?_⟩
    have k := (B'.weak d m z i bot_le w).trans (head d m l (bot_le.trans_lt w))
    rcases k.eq_or_lt with eq|lt
    · exact (congrArg (fun z : R5WRead.Letter H K L => (ofLex z).1) eq).le
    exact B'.smaller lt
  let P := fun x y => ∃ d, use d ∧ enc d = y ∧ B'.row d = x
  have t : Var {old} (old (V := V)) := rfl
  have q := lift₂ (x := Prod.snd) (y := Prod.fst) B'.read (Var.snd _ _) (t.fst _)
  obtain ⟨s,w⟩ := R5ZHZYL.collectOld gl names (P := P) q.read r
  refine ⟨s,fun d m l => ?_⟩
  obtain ⟨_,v,y,f,rfl,e⟩ := w _ (rows d m l) ⟨_,d,m,rfl,rfl⟩
  rwa [← B'.row_inj f m e]

/-- 只排除同名更小的坏项，初切有限命中已足够。 -/
def Protected {H : HeadData V} (h : letI := numOrder H; KeyDecode.Numbers Q) (Z : Fibre H K (O H)) (J : letI := numOrder H; letI := numBot (H := H) h; Tails (Num V) (Old V)) (x : Old V) :=
  letI := numOrder H
  letI := numBot (H := H) h
  ∀ y, Z.key y < Z.key x → Z.size y < Z.size x → Z.bad J (Z.name x) y → False

include pay in
theorem stop (gl : Bare.Global M.toHeadData (k+2)) (names : BareRun.Named M.toHeadData) (h : letI := numOrder M.toHeadData; KeyDecode.Numbers Q)
    (inj : Injective enc) {v : Num V → C}
    (ad : Admissible M.toHeadData (enc ∘ v)) (valid : ∀ i, use (v i)) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ D : Tails (Num V) (Old V), D.admissible = Admissible M.toHeadData →
    (∀ x, closed x → T'.selected D x) → (∀ x, picked x → Protected h Z' D x) → StrictAnti v → False := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm closedSel pickedSel lt
  have ar := readRows B' gl names inj ad valid
  obtain ⟨u,m⟩ := R5WLimits.value_set ar
  obtain ⟨s,r⟩ := R5WRead.values H u
  obtain ⟨g,q⟩ := B'.test s
  have mem (i j) (l : j < B'.len (v i)) : Mem (part V) (B'.kid (v i) j) s :=
    r _ _ _ ((m _).mpr ⟨i,rfl⟩) (B'.atKid _ (valid i) _ l)
  let Y : R5WRead.Rows H (R5WRead.Letter H K L) :=
    ⟨_,ar,B'.len ∘ v,B'.kid ∘ v,fun i => B'.dom _ (valid i),fun i => B'.atKid _ (valid i),
      B'.key,g,fun i j k l t => (q _ _ (mem i k l) (mem j k t)).trans (B'.eq _ _ (valid i) (valid j) k l t)⟩
  let W : R5WRead.Split Y := ⟨B'.tag,fun _ => false,B'.low,fun _ _ _ _ l =>
    (B'.smaller l).lt_or_eq.imp_right fun e => ⟨e,le_rfl⟩⟩
  obtain ⟨d,old,dec,used,tag,_⟩ := W.constant names h (fun i => B'.weak _ (valid i)) D adm
    (fun i j l => B'.split _ _ (valid i) (valid j) (lt l))
  have cmp {i j : Num V} (l : i < j) := ((R5WRead.letter_lt
    (show B'.key (d j) < B'.key (d i) from dec l)).resolve_left
      ((tag j).trans (tag i).symm).not_lt).2.resolve_left (lt_irrefl false)
  have bill (i) : (B'.tag (d i) = ⊥ ∧ T'.member (d i) ∧ ∃ z, closed z ∧ T'.key (d i) < T'.key z ∧ T'.size (d i) < T'.size z) ∨
      (B'.tag (d i) ≠ ⊥ ∧ Z'.member (d i) ∧ Z'.name (d i) = B'.tag (d i) ∧
        ∃ z, picked z ∧ Z'.name z = B'.tag (d i) ∧ Z'.key (d i) < Z'.key z ∧ Z'.size (d i) < Z'.size z) := by
    obtain ⟨j,k,l,e⟩ := used i
    rw [← e]; exact pay _ (valid j) k l
  rcases bill ⊥ with ⟨e,_,z,t,k,r⟩|⟨ne,_,_,z,t,eq,k,r⟩
  · have all (i) : B'.tag (d i) = ⊥ := (tag i).trans e
    exact T'.replacement D (closedSel z t) k r ⟨d,⟨old,
      fun i => ⟨((bill i).resolve_right fun a => a.1 (all i)).2.1,Subsingleton.elim ..⟩,
      fun {_ j} l => (cmp l).2.1 (all j)⟩,rfl⟩
  have all (i) : B'.tag (d i) ≠ ⊥ := fun l => ne ((tag i).symm.trans l)
  exact pickedSel z t _ k r ⟨d,⟨old,fun i => by
    obtain ⟨_,a,b,_⟩ := (bill i).resolve_left fun b => all i b.1
    exact ⟨a,b.trans ((tag i).trans eq.symm)⟩,fun {_ j} l => (cmp l).2.2 (all j)⟩,rfl⟩
end R5ZHZYL
