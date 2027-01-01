import R5ZOYTrace
import R5ZOYSignal

/-! §9.1 在已回填的早父余列之前接一段。比较只在旧表和余列上进行。 -/
namespace R5Z.OY.Physical
open OmegaY.Normalization.Scale
variable {A : Table} {x i j q u p r : ℕ} {b g h : Addr} {V : Column}

def attach (A : Table) (q : ℕ) (b : Addr) (V : Column) : Column :=
  fun g i => single A q b g i ∨ V g i

/-- 在早父 p 接收以前，最后发送者读出的余字。这里不要求新列合法。 -/
def Turn (A : Table) (q : ℕ) (b : Addr) (p : ℕ) (V : Column) : Prop :=
  ∃ u X Y, Path A b q u ∧ Next (col A u) b p ∧
    Trace V (p+1) (b < ·) X ∧ Trace (col A u) u (b < ·) Y ∧ X ≤ Y

theorem next_lt (s : Next (col A u) b p) : p < u := by
  obtain ⟨_,_,z⟩ := s.1
  exact Table.lt z

theorem path_le (t : Path A b q u) : u ≤ q := by
  induction t with
  | refl => exact le_rfl
  | tail _ step ih => exact (next_lt step).le.trans ih

theorem path_low (t : Path A b q u) : SameLow (col A q) (col A u) b u := by
  induction t with
  | refl => exact fun ⦃_ _⦄ _ _ => Iff.rfl
  | tail _ step ih =>
    obtain ⟨_,e,w⟩ := step.1
    exact fun ⦃_ _⦄ l k => (ih (l.trans (Table.lt w)) k).trans (Table.branch w l (k.trans e.le))

theorem Turn.left (t : Turn A q b p V) : p < q := by
  obtain ⟨_,_,_,a,s,_⟩ := t
  exact (next_lt s).trans_le (path_le a)

theorem Turn.low (t : Turn A q b p V) (l : i ≤ p) (k : g ≤ b) :
    A g i q ↔ A.Foot g i p := by
  obtain ⟨_,_,_,a,s,_⟩ := t
  obtain ⟨_,e,w⟩ := s.1
  exact (path_low a (l.trans_lt (Table.lt w)) k).trans
    ⟨fun z => Table.Foot.stem z w l (k.trans e.le),fun z => z.depart w (k.trans e.le)⟩

theorem attach_early (t : Turn A q b p V) (v : Fits A x V) (y : V h p) (e : b < h)
    (l : i ≤ p) : attach A q b V g i ↔ V g i := by
  refine ⟨?_,Or.inr⟩
  rintro (⟨w,k⟩|w)
  · have f := (t.low l k).mp (w.resolve_left fun z => (l.trans_lt t.left).ne z.1)
    exact single_sub v y ⟨f,k.trans e.le⟩
  exact w

theorem attach_low (t : Turn A q b p V) (v : Fits A x V) (f : First V p h) (e : b < h)
    (l : i < q) (k : g ≤ b) : attach A q b V g i ↔ A g i q := by
  refine ⟨?_,fun z => .inl ⟨.inr z,k⟩⟩
  rintro (⟨w,_⟩|w)
  · exact w.resolve_left fun z => l.ne z.1
  apply (t.low (f.last w) k).mpr
  rcases (f.last w).eq_or_lt with rfl|a
  · exact .self (v.shape w).1
  exact .inr ((v.branch f.recAt.bit a (k.trans e.le)).mp w)

/-- 在路径中截取跨过 i 的边。若尚未走到发送者，则落点严格晚于 p。 -/
theorem cross (a : Path A b q u) (s : Next (col A u) b p) (k : i ≤ q) :
    (i ≤ u) ∨ ∃ j r, Path A b q j ∧ i ≤ j ∧ p < r ∧ r < i ∧ Next (col A j) b r := by
  induction a generalizing p with
  | refl => exact .inl k
  | @tail j r a d ih =>
    rcases le_or_gt i r with m|m
    · exact .inl m
    rcases ih d with y|y
    · exact .inr ⟨j,r,a,y,next_lt s,m,d⟩
    obtain ⟨w,z,c,n,v,o,t⟩ := y
    exact .inr ⟨w,z,c,n,(next_lt s).trans v,o,t⟩

/-- 对每一个跨过的旧位置取反列界。跳步时用严格高边，最后一步用字序。 -/
theorem attach_gap (o : A.Ordered) (t : Turn A q b p V) (v : Fits A x V)
    (f : First V p h) (e : b < h) (l : p < i) (k : i ≤ q) :
    Dom (attach A q b V) (col A i) i := by
  have low : ∀ {j}, Path A b q j → SameLow (attach A q b V) (col A j) b j := by
    intro j a r g d m
    exact (attach_low t v f e (d.trans_le (path_le a)) m).trans (path_low a d m)
  have follow : ∀ {j}, i ≤ j → Dom (col A j) (col A i) i := by
    intro j z
    rcases z.eq_or_lt with rfl|d
    · exact Dom.refl _ _
    exact o d
  obtain ⟨u,X,Y,a,s,w,z,y⟩ := t
  rcases cross a s k with m|⟨j,r,c,n,d,h',edge⟩
  · have d := (trace_order v (A.fits u)
      (w.widen (next_lt s) (fun ⦃_ _⦄ _ h => Nat.lt_succ_of_le (f.last h))) z).mpr y
    apply Dom.trans _ (follow m)
    intro r g r0 bit no
    have big : b < g := lt_of_not_ge fun b0 => no ((low a (r0.trans_le m) b0).mp bit)
    have vb := bit.resolve_left fun t => big.not_ge t.2
    obtain ⟨j,c,hj,_,u0,nv⟩ := d (r0.trans_le m) ⟨big,vb⟩ (fun t => no t.2)
    refine ⟨j,c,hj,(s.2 u0.1 u0.2).trans_lt l,u0.2,?_⟩
    exact fun y => nv ⟨u0.1,y.resolve_left fun t => u0.1.not_ge t.2⟩
  apply Dom.trans _ (follow n)
  intro w g w0 bit no
  have big : b < g := lt_of_not_ge fun b0 => no ((low c (w0.trans_le n) b0).mp bit)
  obtain ⟨u',high',at'⟩ := edge.1
  exact ⟨r,u',(f.last (bit.resolve_left fun t => big.not_ge t.2)).trans_lt d,h',at',
    fun z => d.not_ge (f.last (z.resolve_left fun t => high'.not_ge t.2))⟩

def Bounded (A : Table) (q : ℕ) (V : Column) : Prop :=
  ∀ ⦃i⦄, i ≤ q → Dom V (col A i) i

theorem attach_bounded (o : A.Ordered) (t : Turn A q b p V) (v : Fits A x V)
    (f : First V p h) (e : b < h) (d : Bounded A p V) : Bounded A q (attach A q b V) := by
  intro i k
  rcases le_or_gt i p with m|m
  · have z : Agree (attach A q b V) V i := fun ⦃_ _⦄ l =>
      attach_early t v f.recAt.bit e (l.le.trans m)
    exact z.dom.trans (d m)
  exact attach_gap o t v f e m k

theorem attach_fits (o : A.Ordered) (t : Turn A q b p V) (v : Fits A x V)
    (f : First V p h) (e : b < h) (d : Bounded A p V) (loc : Loc A q b) (l : q < x) :
    Fits A x (attach A q b V) := by
  have s := single_fits loc l
  have limit : ∀ ⦃i g⦄, attach A q b V g i → i ≤ q := fun ⦃_ _⦄ w =>
    w.elim (fun z => z.1.le) (fun y => (f.last y).trans t.left.le)
  refine ⟨fun ⦃_ _⦄ w => w.elim (fun z => s.shape z) (fun z => v.shape z),?_,?_,?_,
    fun ⦃_ _⦄ w => attach_bounded o t v f e d (limit w)⟩
  · rintro a i g j (w|w) m k
    · exact (attach_low t v f e (m.trans_le w.1.le) (k.trans w.2)).trans (w.1.branch m k)
    exact (attach_early t v f.recAt.bit e (m.le.trans (f.last w))).trans (v.branch w m k)
  · rintro a i g (w|w) u k
    · exact .inl (s.lower w u k)
    exact .inr (v.lower w u k)
  refine (s.finite.union v.finite).subset ?_
  rintro g ⟨i,w|w⟩
  · exact .inl ⟨i,w⟩
  exact .inr ⟨i,w⟩

end R5Z.OY.Physical
