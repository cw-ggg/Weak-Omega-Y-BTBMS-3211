import R5ZHZYScanRead
set_option autoImplicit false
namespace R5ZHZYScan
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second Formula Function
open BoundedDef HullClosure
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ}
theorem collect (M : Bare.Ground V) (levels : Bare.Global M.toHeadData n) (large : 1 < n) (names : BareRun.Named M.toHeadData)
    (P : Num V → Old V → Prop)
    (p : Def V (up {nat} old) (fun z => P z.1 z.2))
    (ok : ∀ n, ∃ y, P n y) :
    ∃ B : Old V, ∀ n, ∃ y, Mem (part V) y B ∧ P n y := by
  let H := M.toHeadData
  obtain ⟨A,h,law,mix,_⟩ := names.arithmetic
  letI := numOrder H
  obtain ⟨proj⟩ := EdgeCode.projections names.frame A h.zero h.succ law mix
  obtain ⟨ls⟩ := HullCatalog.listings H M.hc M.vl
  let C : Resources H A := ⟨ls,proj,M.no⟩
  obtain ⟨w,c,g,z,hw,t,strict,anchor⟩ := levels
  have high := Bare.above_height H hw large t
  obtain ⟨k,a,sl,run,_⟩ := strict.cut H high
  obtain ⟨L,F⟩ := PacketTower.family H run
  have top : Levels.Through V H.height H.height := .inr rfl
  have head : L H.height = H.carrier := by
    rcases anchor with ⟨rfl,_⟩|⟨v,t,row⟩
    · exact (irreflexive H _ high).elim
    exact (F.unique ((sl.same top _ _ _).mp row)).symm
  have low (q : Cut H) : Levels.Through V H.height (label q) :=
    .inl (top.down run.1 q.property.2)
  let Q := fun (n : Num V) (q : Cut H) => ∃ y : Old V, Mem V y.val (L (label q)) ∧ P n y
  have small : Def V (up {nat} label) (fun z => Q z.1 z.2) := by
    let Γ := up {nat (V := V)} (label (H := H))
    have test : Def V (up (up Γ id) old) (fun z => P z.1.1.1 z.2) := by
      apply p.comp (fun z : ((Num V × Cut H) × U) × Old V => (z.1.1.1,z.2))
      rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
      · exact Term.snd _ _
      obtain rfl : j = nat := hj
      exact (((show Term {nat} (nat (V:=V)) from .inl rfl).fst label).fst id).fst old
    have q := PacketTower.atLevel H k (Term.snd {nat} label)
      (((Def.mem (Term.snd (up Γ id) old) ((Term.snd Γ id).fst old)).and test).ex (olds H))
    apply q.congr
    intro z
    constructor
    · rintro ⟨a,ha,y,hy,py⟩
      exact ⟨y,(F.iff (low z.2)).mp ha ▸ hy,py⟩
    exact fun t => ⟨_,(F.iff (low z.2)).mpr rfl,t⟩
  have total (n : Num V) : ∃ q, Q n q := by
    obtain ⟨y,py⟩ := ok n
    have lim : ¬ ∃ t, Levels.Before V t H.height := by
      rintro ⟨t,ht,hb⟩
      obtain ⟨j,mj,tj⟩ := limit H t ht
      rcases hb _ mj with e|rfl
      · exact irreflexive H _ (H.height_ord.2 _ ht _ e _ tj)
      exact irreflexive H _ tj
    have my : Mem V y.val (L H.height) := head.symm ▸ (H.old _).mp y.property
    obtain ⟨_,_,row⟩ := F.rows _ top
    obtain ⟨u,mu,a,v,t,row',mem⟩ :=
      ((run.2.2.2.1 _ _ _ _ row).2.2.2.2.1 ⟨fun e => e _ (omega_below H),lim⟩ _).mp my
    obtain rfl := F.unique row'
    obtain ⟨x,lx,hx⟩ := (chart H).lim _ (max_lt (gamma_lt H) (old_iff H ⟨u,.inl mu⟩ |>.mpr mu))
    obtain ⟨lo,lt⟩ := max_lt_iff.mp hx
    let cut : Cut H := ⟨x,lo,lx⟩
    exact ⟨cut,y,F.nested H u _ lt (low cut) _ mem,py⟩
  have mono (n : Num V) : Monotone (Q n) := by
    rintro x y le ⟨z,mz,pz⟩
    rcases le.lt_or_eq with lt|rfl
    · exact ⟨z,F.nested H _ _ lt (low y) _ mz,pz⟩
    exact ⟨z,mz,pz⟩
  obtain ⟨q,qall⟩ := C.bound Q small total mono
  obtain ⟨y,my,_⟩ := qall A.zero
  obtain ⟨j,lj,hj⟩ := PacketTower.succ H H.height_ord (i := label q) q.property.2
  have step := (F.step H (top.trans run.1 lj) hj (F.trans H _ (low q))).1
  have oldB : Mem V (L (label q)) H.carrier := by
    rw [← head]
    rcases lj with l|rfl
    · exact F.nested H j _ l top _ (step.level H my)
    exact step.level H my
  exact ⟨⟨_,(H.old _).mpr oldB⟩,qall⟩

open PacketTower
theorem collect_set (M : Bare.Ground V) (levels : Bare.Global M.toHeadData n) (large : 1 < n) (names : BareRun.Named M.toHeadData)
    (a : Old V) (R : U → U → Prop) (p : R5WLogic.Small V R) :
    ∃ b : Old V, ∀ z, Mem V z a.val → (∃ y, Mem V y M.carrier ∧ R z y) →
      ∃ y, Mem V y b.val ∧ R z y := by
  let H := M.toHeadData
  by_cases ne : ∃ z, Mem (part V) z a
  · obtain ⟨g,f,t⟩ := M.hc (NatPlus.wObj H) ((H.nameOmega _).mpr rfl) a ne
    let P := fun (n : Num V) (u : Old V) => ∃ z : Old V, Graph.Entry V g.val n.val z.val ∧
      ((∃ y, Mem V y H.carrier ∧ R z.val y) → R z.val u.val)
    have small : Def V (up {nat} old) (fun w => P w.1 w.2) := by
      let Γ := up {nat (V := V)} (old (V := V))
      let x := Term.snd Γ (old (V := V))
      let l : Term {nat} (nat (V := V)) := .inl rfl
      exact ((Def.entry (Term.const g.val) ((l.fst old).fst old) x).and
        ((exists_mem (Term.const H.carrier) (p (x.fst id) (Term.snd _ _))).imp
          (p x ((Term.snd _ _).fst old)))).ex (olds H)
    have ok (n) : ∃ y, P n y := by
      obtain ⟨z,q,_⟩ := f.2 _ (NatPlus.mem H n)
      have e := (Image.entry_part H _ _ _).mp q
      by_cases h : ∃ y, Mem V y H.carrier ∧ R z.val y
      · obtain ⟨y,m,r⟩ := h
        exact ⟨⟨_,(H.old _).mpr m⟩,z,e,fun _ => r⟩
      exact ⟨a,z,e,fun l => (h l).elim⟩
    obtain ⟨b,hb⟩ := collect M levels large names P small ok
    refine ⟨b,fun z mz q => ?_⟩
    let u : Old V := ⟨_,H.closed a.property mz⟩
    obtain ⟨x,m⟩ := (t u).mp mz
    obtain ⟨n,rfl⟩ := NatPlus.numbers H x (f.domain m)
    obtain ⟨y,my,v,r,s⟩ := hb n
    have e := f.single m ((Image.entry_part H _ (OldInduction.old H n) v).mpr r)
    exact ⟨_,my,show R u.val y.val from e.symm ▸ s (e ▸ q)⟩
  exact ⟨a,fun z m => (ne ⟨⟨z,H.closed a.property m⟩,m⟩).elim⟩


end R5ZHZYScan
