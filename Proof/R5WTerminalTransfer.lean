import R5WTerminalRead
import R5WRebaseOpen
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WTerminal
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze
open R5WChanges (Live present shortest same_step earlier_head)
noncomputable section
variable {U X Y K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r t f : Old V} {z w i j : Num V} {a b : O H}
variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (m : Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
open R5WRebase (Occ limit Common SelfTable Increases scope)
open R5WFreeze (Slot)
open Classical
include m first run in
theorem zero_slot (pick : F.picked (view V g) F.first x) : ∃ i, R5WFreeze.Slot R H x i (zero H) := by
  have low : Def V {old} (fun x => ∃ i, R5WFreeze.Slot R H x i (zero H)) := by
    refine exN H ?_
    intro Y Δ π n i p
    exact slot_def R names (x := π) (i := i) (a := fun _ => zero H) (n.term (.inl rfl)) p (Term.const _)
  refine ascend m first run low ?_ ?_ pick
  · intro p q st _ _;exact ⟨_,(Load.slot R (zero_load R st)).mpr (one_entry.mpr ⟨rfl,rfl⟩)⟩
  rintro b s p q h _ _ load st _ ⟨i,t⟩
  exact ⟨i,(inherit_slots R load st).mpr (.inl t)⟩

def OriginSlot (R : RawModel (Tests V)) (H : HeadData V) (x : Old V) (a : O H) (i : Num V) (b : O H) :=
  R5WFreeze.Slot R H x i b ∨ i = limit R H x ∧ b = a

structure Transfer (R : RawModel (Tests V)) (H : HeadData V) (x : Old V) (a : O H) (y : Old V)
    (z : Num V) : Prop where
  atSite : loc R (R5WFreeze.address R H y) = z
  real : col R (R5WFreeze.address R H y) < len R (word R (R5WFreeze.address R H y))
  zero : ∃ i, R5WFreeze.Slot R H y i (zero H)
  below : ∀ i b, R5WFreeze.Slot R H y i b → OriginSlot R H x a i b

include m first run src pool in
theorem transfer (mother : F.mother (view V g) F.first a x) (pos : zero H < a)
    (v : j < lenAt R H x) (open' : (First F g).name (kid R H a x j) ≠ ⊥) :
    Transfer R H x a (kid R H a x j) (scope R H x j) := by
  have pick := mother.1
  have obs := point m first run src pool a mother pos v
  obtain ⟨z,f,l⟩ := loaded m first (present run pick)
  unfold scope R5WRebase.atKid
  unfold lenAt at v;rw [address_eq R l] at v obs ⊢
  have zero := zero_slot m first run pick
  have site := obs.2.1;unfold R5WRebase.atKid at site;rw [address_eq R l] at site
  have real : col R (R5WBranches.index R z j) < len R (word R (R5WBranches.index R z j)) := by
    simp only [col,word,site,R5WRebase.childSite,R5WMixedRows.entry,R5WPool.site,layer,R.left_pair,R.right_pair]
    exact (direct R v).2.1
  rcases (classify m first run src pool a pick l v).2 with ⟨c,_⟩|⟨_,⟨st,eq⟩|⟨_,reuse⟩⟩
  · apply False.elim;apply open';apply obs.1.shut.mp
    rw [site];simp only [R5WRebase.childSite,R5WMixedRows.entry,R5WMixed.Shut,R5WPool.site,layer,R.left_pair,R.right_pair];exact c
  · rw [eq]
    obtain ⟨i,h⟩ := zero
    refine ⟨by rw [address_eq R (push_load R l st)];exact site,
      by rw [address_eq R (push_load R l st)];exact real,⟨_,(inherit_slots R l st).mpr (.inl h)⟩,?_⟩
    unfold OriginSlot R5WRebase.limit;rw [address_eq R l]; exact fun _ _ => (inherit_slots R l st).mp
  obtain ⟨_,t,q,h,p,path,taken,ll,st,lt,_,step,_,_,_,copy,_⟩ := reuse
  have eq := (same_step st).2.symm.trans (same_step step).2
  have out := load_copy ll copy (by
    unfold phys R5WPool.number;rw [show R5WPool.bottom R _ = _ from eq];exact R5WBlocks.shift_strict R _ lt)
      (fun _ e => (reply_unique R st.2.2.2.2 e) ▸ step.2.2.2.2)
  obtain ⟨i,h⟩ := zero_slot m first run taken
  exact ⟨by rw [address_eq R out];exact site,by rw [address_eq R out];exact real,
    ⟨_,(Load.slot R out).mpr ((Load.slot R ll).mp h)⟩,fun _ _ k =>
      .inl (prefix_slot m first run pick path ((Load.slot R ll).mpr ((Load.slot R out).mp k)))⟩

theorem slot_lt (p : R5WFreeze.Slot R H x i b) : i < limit R H x := by
  obtain ⟨_,_,l,e⟩ := p
  unfold R5WRebase.limit;rw [address_eq R l];exact (l.1 _ _ e).1

theorem old_occ (p : R5WFreeze.Slot R H x i b) : Occ R x (limit R H x) b :=
  ⟨i,slot_lt p,R5WKeys.ink_eq R ⟨i,rfl,p⟩⟩

structure Scale (R : RawModel (Tests V)) (H : HeadData V) (x : Old V) (a : O H)
    (f B : Num V) (r : O H → Num V) : Prop where
  value : ∀ i b, OriginSlot R H x a i b → get R f i = r b ∧ r b ≤ B
  mono : ∀ i b, OriginSlot R H x a i b → ∀ c, b < c → r b < r c

variable {h : Old V} {bnd : Num V} {score : O H → Num V}

theorem Transfer.origin (v : Transfer R H x a y z) (u : Occ R y (limit R H y) b) :
    ∃ i, OriginSlot R H x a i b := by
  obtain ⟨i,_,eq⟩ := u
  unfold R5WKeys.ink at eq
  split at eq
  · rename_i t
    obtain ⟨j,_,slot⟩ := t.choose_spec;exact ⟨j,v.below _ _ (eq ▸ slot)⟩
  obtain ⟨j,slot⟩ := v.zero;exact ⟨j,v.below _ _ (eq ▸ slot)⟩

theorem Transfer.inc (v : Transfer R H x a y z) (u : Transfer R H t a h w)
    (s : Scale R H x a i bnd score) (l : Scale R H t a j bnd score) : Increases R H y h score := by
  rintro b (p|p)
  · obtain ⟨k,q⟩ := v.origin p; exact s.mono k b q
  obtain ⟨k,q⟩ := u.origin p;exact l.mono k b q

def Under (R : RawModel (Tests V)) (H : HeadData V) (x : Old V) (a : O H) :=
  ∀ i b, R5WFreeze.Slot R H x i b → b < a

theorem common_scale (v : Common R x y a i j bnd) (hx : Under R H x a) (hy : Under R H y a) :
    ∃ r, Scale R H x a i bnd r ∧ Scale R H y a j bnd r := by
  obtain ⟨p,q,r,e,l,u,g⟩ := v
  let s := fun b => if a < b then R.S bnd else r b
  have old (t : Old V) (d : Under R H t a) (k : Num V) (eq : get R k (limit R H t) = bnd)
      (h : ∀ z < limit R H t, get R k z = r (R5WKeys.ink R H t (R.S z)) ∧ get R k z < bnd)
      (use : ∀ b, Occ R t (limit R H t) b → ∀ c, b < c → r b < r c) : Scale R H t a k bnd s := by
    have val : ∀ i b, OriginSlot R H t a i b → get R k i = s b ∧ s b ≤ bnd := by
      rintro i b (v|⟨rfl,rfl⟩)
      · have z := h _ (slot_lt v)
        rw [R5WKeys.ink_eq R ⟨_,rfl,v⟩] at z
        simp only [s,if_neg (d i b v).asymm];exact ⟨z.1,z.1.symm.le.trans z.2.le⟩
      simp [s,e,eq]
    refine ⟨val,?_⟩
    intro i b w c lt
    by_cases high : a < c
    · rw [show s c = R.S bnd from if_pos high];exact (R5WBlocks.lt_next R).mpr (val i b w).2
    rcases w with v|⟨_,rfl⟩
    · simp only [s,if_neg high,if_neg (d i b v).asymm];exact use _ (old_occ v) _ lt
    exact (high lt).elim
  exact ⟨s,old x hx i p.1 l (fun b t => g b (.inl t)),old y hy j q.1 u (fun b t => g b (.inr t))⟩

include m first run in
theorem self_scale (pick : F.picked (view V g) F.first x) (hx : Under R H x a) (table : SelfTable R H x i) :
    ∃ r, Scale R H x a i (limit R H x) r := by
  obtain ⟨z,f,l⟩ := loaded m first (present run pick)
  have less (k b j c) (v : OriginSlot R H x a k b) (w : OriginSlot R H x a j c) (lt : k < j) : b < c := by
    rcases v with v|⟨rfl,rfl⟩ <;> rcases w with w|⟨rfl,rfl⟩
    · exact (R5WChanges.locate m first run (present run pick) l w).1 k lt _ v
    · exact hx k b v
    · exact (lt.asymm (slot_lt w)).elim
    exact lt.false.elim
  have unique (k b c) (v : OriginSlot R H x a k b) (w : OriginSlot R H x a k c) : b = c := by
    rcases v with v|⟨rfl,rfl⟩ <;> rcases w with w|⟨eq,rfl⟩
    · exact single R v w
    · exact ((slot_lt v).ne eq).elim
    · exact (slot_lt w).false.elim
    rfl
  let r := fun b => if h : ∃ k, OriginSlot R H x a k b then h.choose else R.S (limit R H x)
  have eq (k b) (v : OriginSlot R H x a k b) : r b = k := by
    have h : ∃ j, OriginSlot R H x a j b := ⟨k,v⟩
    rw [show r b = _ from dif_pos h]
    exact le_antisymm (le_of_not_gt fun t => (less _ _ _ _ v h.choose_spec t).false)
      (le_of_not_gt fun t => (less _ _ _ _ h.choose_spec v t).false)
  have bound (k b) (v : OriginSlot R H x a k b) : k ≤ limit R H x := v.elim (fun q => (slot_lt q).le) (fun q => q.1.le)
  refine ⟨r,fun k b v => by rw [eq _ _ v];exact ⟨table k (bound _ _ v),bound _ _ v⟩,?_⟩
  intro k b v c t
  rw [eq _ _ v]; unfold r;split
  · rename_i h
    exact lt_of_not_ge fun w => w.eq_or_lt.elim
      (fun e => t.ne (unique k _ _ v (e ▸ h.choose_spec))) (fun u => t.asymm (less _ _ _ _ h.choose_spec v u))
  exact (R5WBlocks.lt_next R).mpr (bound _ _ v)
end
end R5WTerminal
