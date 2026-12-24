import R5WBranches
import R5WRegisterOrigin
import OneYTruth.Gap.NameList

/-! Old records carry the full numerical walk and a log indexed by physical number. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WFreeze
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {x r s g f : Old V} {z y i j : Num V} {a b : O H}

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (A : RawModel W)
abbrev row (z : N) := get A (word A z) (col A z)
abbrev phys (z : N) := number A (loc A z)

def Step (z y : N) := col A z < col A y ∧ col A y < len A (word A z) ∧
  loc A y = site A (word A z) (base A z) (col A y) ∧ replace A z (col A y) = y ∧
  Reply A (row A y) (phys A z)

end

theorem Step.lt (h : Step R z y) : phys R z < phys R y := by
  unfold phys
  conv_rhs => rw [h.2.2.1]
  simp only [R5WPool.number,R5WPool.bottom,site,R.left_pair,R.right_pair]
  exact R5WBlocks.shift_strict R _ h.1

theorem step_of_move (p : Root R (R.left z) z) (l : col R z < j) (t : j < len R (word R z))
    (q : Reply R (get R (word R z) j) (phys R z)) : Step R z (replace R z j) := by
  have e := (p.move _ t).2.1
  simp only [Step,row,col,word,e,layer,site,R.right_pair,R.left_pair]
  exact ⟨l,t,trivial,trivial,q⟩

theorem reply_unique (p : Reply R y i) (q : Reply R y j) : i = j := by
  rcases p with ⟨a,c⟩|⟨a,c⟩ <;> rcases q with ⟨b,d⟩|⟨b,d⟩
  · exact first_eq R c d
  · contradiction
  · contradiction
  exact first_eq R c d

abbrev emptyLog (H : HeadData V) := obj H (zero H)

def put (H : HeadData V) (g : Old V) (j : Num V) (a : O H) :=
  (NameCode.adjoin H g (NameCode.pair H (numeral H j) (obj H a))).choose

def pack (H : HeadData V) (a : O H) (r : Old V) (z : Num V) (g : Old V) :=
  NameCode.pair H (obj H a) (NameCode.pair H r (NameCode.pair H (numeral H z) g))

def Entry (H : HeadData V) (g : Old V) (j : Num V) (a : O H) :=
  Graph.Entry (part V) g (numeral H j) (obj H a)

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem put_entry : Entry H (put H g j a) i b ↔ Entry H g i b ∨ i = j ∧ b = a := by
  have h := (NameCode.adjoin H g (NameCode.pair H (numeral H j) (obj H a))).choose_spec
  constructor
  · rintro ⟨v,t,p⟩
    rcases (h _).mp t with m|rfl
    · exact .inl ⟨_,m,p⟩
    obtain ⟨e,u⟩ := p.injective (NameCode.pair_spec H _ _)
    exact .inr ⟨OldInduction.old_inj H e,obj_inj H u⟩
  rintro (⟨v,t,p⟩|⟨rfl,rfl⟩)
  · exact ⟨_,(h _).mpr (.inl t),p⟩
  exact ⟨_,(h _).mpr (.inr rfl),NameCode.pair_spec H _ _⟩

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem one_entry : Entry H (put H (emptyLog H) j a) i b ↔ i = j ∧ b = a := by
  rw [put_entry,or_iff_right];rintro ⟨v,t,_⟩; exact HeadClock.empty H v t

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem pack_unique (p : pack H a r z g = pack H b s y f) : a = b ∧ r = s ∧ z = y ∧ g = f := by
  obtain ⟨u,p⟩ := NameCode.pair_inj p
  obtain ⟨v,p⟩ := NameCode.pair_inj p
  obtain ⟨w,t⟩ := NameCode.pair_inj p
  exact ⟨obj_inj H u,v,OldInduction.old_inj H w,t⟩

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem pack_ne : pack H a r z g ≠ numeral H y := by
  intro e
  have p := NameCode.pair_eq.mp (show NameCode.pair H (obj H a) _ = numeral H y from e)
  obtain ⟨t,m,u⟩ := p.coords.mpr (.inl (rfl : obj H a = obj H a))
  exact irreflexive H _ (p.shared ((ord H (HeadClock.cast H y)).1 t m _ u))

def ValidLog (H : HeadData V) (z : Num V) (g : Old V) :=
  ∀ i b, Entry H g i b → i < phys R z ∧ ∀ c, Entry H g i c → b = c

def Load (H : HeadData V) (x : Old V) (z : Num V) (g : Old V) :=
  ValidLog R H z g ∧ ((x = numeral H z ∧ ∃ j, Reply R (head R z) j ∧
    put H (emptyLog H) j (zero H) = g) ∨ ∃ a r, pack H a r z g = x)

theorem Load.unique (p : Load R H x z g) (q : Load R H x y f) : z = y ∧ g = f := by
  rcases p.2 with ⟨rfl,i,h,rfl⟩|⟨a,r,rfl⟩ <;> rcases q.2 with ⟨e,j,t,rfl⟩|⟨b,s,e⟩
  · obtain rfl := OldInduction.old_inj H e
    rw [reply_unique R h t]; exact ⟨rfl,rfl⟩
  · exact (pack_ne e).elim
  · exact (pack_ne e).elim
  exact (pack_unique e.symm).2.2

def Slot (H : HeadData V) (x : Old V) (i : Num V) (a : O H) :=
  ∃ z g, Load R H x z g ∧ Entry H g i a

theorem Load.slot (p : Load R H x z g) : Slot R H x i a ↔ Entry H g i a := by
  refine ⟨?_,fun h => ⟨_,_,p,h⟩⟩
  rintro ⟨_,_,q,w⟩
  exact (Load.unique R q p).2 ▸ w

theorem single (p : Slot R H x i a) (q : Slot R H x i b) : a = b := by
  obtain ⟨_,_,w,t⟩ := p
  exact (w.1 _ _ t).2 b ((Load.slot R w).mp q)

def Child (H : HeadData V) (a : O H) (r x : Old V) :=
  ∃ z y, Step R z y ∧ ((a = zero H ∧ r = numeral H z ∧ x = numeral H y) ∨
    (zero H < a ∧ ∃ g, Load R H r z g ∧ pack H a r y (put H g (phys R z) a) = x))

theorem zero_load (h : Step R z y) :
    Load R H (numeral H y) y (put H (emptyLog H) (phys R z) (zero H)) := by
  refine ⟨?_,.inl ⟨rfl,_,h.2.2.2.2,rfl⟩⟩
  intro i b e
  obtain ⟨rfl,rfl⟩ := one_entry.mp e
  exact ⟨Step.lt R h,fun _ e => (one_entry.mp e).2.symm⟩

theorem push_load (p : Load R H r z g) (h : Step R z y) :
    Load R H (pack H a r y (put H g (phys R z) a)) y (put H g (phys R z) a) := by
  refine ⟨?_,.inr ⟨_,_,rfl⟩⟩
  intro i b e
  rcases put_entry.mp e with t|⟨rfl,rfl⟩
  · obtain ⟨l,u⟩ := p.1 _ _ t
    exact ⟨l.trans (Step.lt R h),fun c w => u _ ((put_entry.mp w).resolve_right fun v => l.ne v.1)⟩
  exact ⟨Step.lt R h,fun c w => ((put_entry.mp w).resolve_left fun v => lt_irrefl _ (p.1 _ _ v).1).2.symm⟩

theorem inherit_slots (p : Load R H r z g) (h : Step R z y) :
    Slot R H (pack H a r y (put H g (phys R z) a)) i b ↔
      Slot R H r i b ∨ i = phys R z ∧ b = a := by
  rw [Load.slot R (push_load R p h),put_entry,Load.slot R p]

theorem Child.read (c : Child R H a r x) :
    ∃ z y g, Step R z y ∧ Load R H x y g ∧ Entry H g (phys R z) a ∧
      (zero H < a → ∀ i b, Slot R H x i b ↔ Slot R H r i b ∨ i = phys R z ∧ b = a) := by
  obtain ⟨z,y,h,⟨rfl,rfl,rfl⟩|⟨_,g,p,rfl⟩⟩ := c
  · exact ⟨_,_,_,h,zero_load R h,one_entry.mpr ⟨rfl,rfl⟩,fun t => (lt_irrefl _ t).elim⟩
  exact ⟨_,_,_,h,push_load R p h,put_entry.mpr (.inr ⟨rfl,rfl⟩),fun _ _ _ => inherit_slots R p h⟩
end
end R5WFreeze
