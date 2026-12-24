import R5WCrossStepRecord

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WCrossStep
open R5WFreeze
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
open R5WChart (Event Scan)
variable {n : ℕ} {K : Type} [LinearOrder K] {P : R5WChart.Source H n X}
  {D : Five H (n+2)} {u : Num V → Old V} {p : Ranking H}

variable {r x : Old V} {a : O H} {k : Num V}
theorem first_label (c : Child R H a r x)
    (h : ∀ z g, Load R H x z g → ∀ j, Reply R (head R z) j → k = start R z) : label R H x k = ↑a := by
  obtain ⟨z,y,g,p,l,e,_⟩ := Child.read R c
  rw [h _ _ l _ p.2,label_iff]
  exact ⟨_,_,l,_,(start_iff R).mpr p.2,e⟩

variable (names : BareRun.Named H) (adm : Admissible H u) (B : Scan P D) (k : Keys V K)

def raw (p : Ranking H) := (origin R names adm).raw
  (fun e x => label R H x (B.cut e x)) (fun e x => k.value x (B.cut e x)) (fun _ => p.size)

theorem data (p : Ranking H) : TableData (R5WChart.events P D) (raw R names adm B k p) := by
  have d := R5WFreeze.data R names adm B k p
  exact (origin R names adm).data (fun _ => p.size) d.label d.less

variable {C : Events V (Event P)} (S : Setup C H n K (O H))

structure Matches : Prop where
  first : S.first = R5WChart.first P
  slots : S.slots = R5WFreeze.slots R names
  table : S.raw = raw R names adm B k S.p

variable {R names adm B k S} {g : U}

theorem frozen (m : Matches R names adm B k S) (W : Bits V) : S.Frozen W := by
  intro e x _
  rw [m.table,m.slots]
  exact support R _ _

theorem size (m : Matches R names adm B k S) (W : Bits V) (e : Event P) (x y : Old V)
    (h : S.p.rank x ≤ S.p.rank y) : (S.actual W e).size x ≤ (S.actual W e).size y := by
  change (S.raw e).size x ≤ (S.raw e).size y
  rw [m.table]
  exact S.p.sizeFirst _ _ h

theorem signed (m : Matches R names adm B k S) (h : Physical R B) (a : O H) (r x : Old V)
    (c : Child R H a r x) : (S.raw S.first).name x = ↑a := by
  rw [m.first,m.table]
  exact first_label R c (h.first x)

theorem pool_iff (m : Matches R names adm B k S) (h : Physical R B) (g : U) (a : O H) (x : Old V) :
    ((S.actual (view V g) S.first).member x ∧ (S.raw S.first).name x = ↑a) ↔
      ∃ r, (origin R names adm).request S g a r ∧ Child R H a r x :=
  (origin R names adm).pool S (by rw [m.table]; rfl) (signed m h) g a x

variable {a : O H} {r x q : Old V} {z y i : Num V}

theorem enroll (m : Matches R names adm B k S) (h : Physical R B) (v : S.run g)
    (keep : S.kept (view V g) a S.first) (t : Issued H a q)
    (dom : Graph.OnDomain (part V) q (NatPlus.wObj H)) (hit : At H q i r)
    {f : Old V} (l : Load R H r z f) (w : Step R z y) :
    let x := pack H a r y (put H f (phys R z) a)
    (S.actual (view V g) S.first).member x ∧ (S.raw S.first).name x = ↑a ∧
      ∀ j b, S.slots.atSlot x j b ↔ S.slots.atSlot r j b ∨ j = phys R z ∧ b = a := by
  have pos := ((S.request v _ _).mp keep).1
  have c : Child R H a r (pack H a r y (put H f (phys R z) a)) := ⟨_,_,w,.inr ⟨pos,_,l,rfl⟩⟩
  have b := (pool_iff m h g a _).mpr ⟨_,(origin R names adm).ad S keep v q t dom i r hit,c⟩
  refine ⟨b.1,b.2,?_⟩
  rw [m.slots]
  exact fun _ _ => inherit_slots R l w

theorem mother (m : Matches R names adm B k S) (h : Physical R B) (v : S.run g)
    (live : (S.actual (view V g) S.first).member x) (pos : zero H < a)
    (tag : (S.raw S.first).name x = ↑a) :
    ∃ r z y f, S.mother (view V g) S.first a r ∧ Load R H r z f ∧ Step R z y ∧
      pack H a r y (put H f (phys R z) a) = x ∧
      ∀ j b, S.slots.atSlot x j b ↔ S.slots.atSlot r j b ∨ j = phys R z ∧ b = a := by
  obtain ⟨r,o,z,y,w,c⟩ := (pool_iff m h g a x).mp ⟨live,tag⟩
  obtain ⟨_,f,l,rfl⟩ := c.resolve_left fun t => pos.ne' t.1
  refine ⟨_,_,_,_,(origin R names adm).chosen S v pos o,l,w,rfl,?_⟩
  rw [m.slots]
  exact fun _ _ => inherit_slots R l w

variable {m : ℕ} {A : R5WCode.Decoder m} {d : Num V → Num V}

theorem posts (names : BareRun.Named H) (adm : Admissible H u) (k : Keys V K) (p : Ranking H)
    (h : Physical R B) (s : Source R A d) (w : ∀ i, R5WBlocks.member H R d (u i)) :
    Posts R u (raw R names adm B k p (R5WChart.first P)) := by
  intro x t
  obtain ⟨i,c⟩ := ticket R s w t
  exact ⟨⟨_,_,.inl ⟨rfl,i,rfl⟩,c⟩, first_label R c (h.first x)⟩


theorem issue_zero (m : Matches R names adm B k S) (h : Physical R B) (g : U)
    (e : u i = numeral H z) (st : Step R z y) :
    (S.actual (view V g) S.first).member (numeral H y) ∧
    (S.raw S.first).name (numeral H y) = ↑(zero H) :=
  (pool_iff m h g _ _).mpr ⟨_,⟨.inl ⟨rfl,i,e⟩,.inl rfl⟩,_,_,st,.inl ⟨rfl,rfl,rfl⟩⟩

/-- 跨层正签发所用的地址是规范步迹，原池及原日志可同时核对。 -/
theorem enroll_height (m : Matches R names adm B k S) (h : Physical R B) (v : S.run g)
    (keep : S.kept (view V g) a S.first) (t : Issued H a q)
    (dom : Graph.OnDomain (part V) q (NatPlus.wObj H)) (hit : At H q i r)
    {f : Old V} (l : Load R H r z f) {j b : Num V} (hj : j < len R (row R z))
    (hb : b < len R (height R z j)) (reply : Reply R (get R (height R z j) b) (phys R z)) :
    ∃ y, Below R z y ∧ word R y = height R z j ∧ col R y = b ∧
      R5WBranches.base R y = R.S (phys R z) ∧
      let x := pack H a r y (put H f (phys R z) a)
      (S.actual (view V g) S.first).member x ∧ (S.raw S.first).name x = ↑a ∧
      (∀ j b, S.slots.atSlot x j b ↔ S.slots.atSlot r j b ∨ j = phys R z ∧ b = a) ∧
      ¬ (R5WFreeze.origin R names adm).stock x := by
  have req := (origin R names adm).ad S keep v q t dom i r hit
  have pos := ((S.request v _ _).mp keep).1
  have p := ((origin R names adm).chosen S v pos req).1
  have live := R5WChanges.present v p
  have mem := ((S.bottom_mem _ r).mp live).1
  rw [m.table] at mem
  obtain ⟨_,_,_,c⟩ := mem
  obtain ⟨_,w,_,st,load,_⟩ := Child.read R c
  obtain rfl := (Load.unique R load l).1
  obtain ⟨y,down,wordEq,baseEq,colEq,_⟩ := enter R st.1.2.1 hj hb
  have step : Step R _ y := ⟨down,by rw [row,wordEq,colEq];exact reply⟩
  obtain ⟨a₀,a₁,a₂⟩ := enroll m h v keep t dom hit l step
  exact ⟨_,down,wordEq,colEq,baseEq,a₀,a₁,a₂,no_old_stock R names adm step.2
    (by rw [baseEq];exact (R5WBlocks.lt_next R).mpr le_rfl) (push_load R l step)⟩
end
end R5WCrossStep
