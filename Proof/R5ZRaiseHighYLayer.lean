import R5ZRaiseImageY
import R5ZRaisedInsideY
import R5ZRaiseTagsY
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZRaiseHighY
open R5Z R5Z.Cantor R5Z.Cantor.Codec R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZZoneYRun R5ZYZone R5ZRaiseImageY
open R5Z.Letter hiding Stop
variable {b : Books} {v y : Word} {u : ChargeLabel.Layer} {t : Tree} {n i : ℕ}

structure Tables (b : Books) : Prop where
  old : Table.Valid Y.score b.old
  high : b.high.Pairwise (· < ·)
  real : ∀ f ∈ b.high, RealHead f

theorem Tables.order (o : Tables b) : Named.BookOrder words Y b :=
  ⟨words_ok,Named.words_order,o.old,o.high⟩

theorem matching (o : Tables b) (h : ChargeLabel.Valid b.old.length u)
    (r : ∀ i ∈ Charge.trace u, i < b.high.length) : ∃ t, Named.Matched words Y b t u := by
  induction h with
  | @low l p k =>
    obtain ⟨a,m⟩ := (Table.expand_iff (w:=b.old) (t:=ChargeLabel.sized (number l))).mpr k
    have f := (Across.change m).lawful o.old.back p
    obtain ⟨z,d,_⟩ := words_ok.write a f
    have eq : (words.read (Y.raw z)).term = a.term := by rw [←d,words_ok.fixed_write f]
    obtain ⟨c,e,j⟩ := (Table.roundtrip o.old.order (words.read (Y.raw z))
      (ChargeLabel.sized (number l))).mpr ⟨a,m,eq.symm⟩
    change c.term = number l at j
    have a' := Named.Assigned.tail (w:=b) (C:=words) e
    rw [j,parts_number] at a'
    refine ⟨_,a',?_⟩
    intro x h;obtain rfl := List.mem_singleton.mp h;exact ⟨_,rfl⟩
  | @tree i a c _ _ _ _ left right =>
    have z := r i List.mem_cons_self
    obtain ⟨x,j,k⟩ := left (fun _ m => r _ (.tail _ (List.mem_append_left _ m)))
    obtain ⟨y,p,q⟩ := right (fun _ m => r _ (.tail _ (List.mem_append_right _ m)))
    exact ⟨.node b.high[i] x y,.node ((Table.lookup o.high).mpr (List.getElem?_eq_getElem z)) j p,
      List.forall_mem_append.mpr ⟨k,q⟩⟩

structure Reading (b : Books) (y : Word) (u : ChargeLabel.Layer) : Prop where
  valid : ChargeLabel.Valid b.old.length u
  write : ∀ n, ChargeLabel.budget u ≤ n → words.writeLayer b.old.length n u = some y
  seen : ∀ i, i ∈ leaves (ChargeLabel.write b.old.length u).term ↔ words.tag i ∈ leaves (words.read y).term
  bound : ∀ i ∈ Charge.trace u, i < b.high.length

theorem read (p : Point y) (h : leaves (words.read y).term ⊆ (common (b.old.length+b.high.length)).old) :
    ∃ u, Reading b y u := by
  obtain ⟨z,rfl⟩ := p
  obtain ⟨a,k⟩ := Table.accepts_iff.mpr h
  obtain ⟨f,d,j⟩ := Table.compressed (validity _) (words_ok.read z).1 k
  obtain ⟨g,e⟩ := ChargeLabel.read_spec b.old.length f
  have r : words.Encoded (Y.raw z) a := by
    apply (Across.change k).reverse.sub
    intro i x u
    obtain ⟨l,m⟩ := List.getElem?_eq_some_iff.mp ((Table.lookup (validity _).order).mp u)
    rw [←m];simp [common]
  refine ⟨_,g,?_,?_,?_⟩
  · intro n w
    rw [writeLayer,ChargeLabel.write_exact w]
    apply words_ok.build_tag;rw [Encoded,e];exact r
  · intro i;rw [e,j]
    constructor
    · rintro ⟨x,m,q⟩
      obtain ⟨l,t⟩ := List.getElem?_eq_some_iff.mp q
      simpa [←t,common] using m
    intro m
    obtain ⟨a,l,q⟩ := List.mem_map.mp (h m)
    obtain rfl := word_ready.tag_order.injective q
    exact ⟨_,m,by simp [common,List.getElem?_range (List.mem_range.mp l)]⟩
  intro i m
  have l := (g.high i).mpr m
  rw [e] at l
  have := d _ l
  simp only [common,List.length_map,List.length_range] at this;omega

theorem Reading.decode (r : Reading b y u) (o : Tables b) (e : Named.Matched words Y b t u) :
    Named.demoteOne words b y = some t :=
  Named.recover words_ok e r.valid o.old o.high le_rfl (r.write _ le_rfl)

theorem head_subset (o : Tables b) (e : Named.Matched words Y b t u) : Named.heads t ⊆ b.high := by
  have k := e.1;clear e
  induction k with
  | tail => exact List.nil_subset _
  | node m _ _ l j => exact List.cons_subset.mpr ⟨List.mem_of_getElem? ((Table.lookup o.high).mp m),
      List.append_subset.mpr ⟨l,j⟩⟩

theorem Reading.tree (r : Reading b y u) (o : Tables b) (e : Named.Matched words Y b t u) :
    R5ZTreeY.Form t ∧ Named.Ordered t := by
  refine ⟨⟨?_,e.2⟩,(o.order.ordered e).mpr r.valid⟩
  exact fun _ m => o.real _ (head_subset o e m)

theorem Reading.paid (r : Reading b y u) (e : Named.Matched words Y b t u) (nz : y ≠ [])
    {ds : Blocks} (g : Graph ds v t) : Paid b (ds,v) y := by
  obtain ⟨z,l,j,_⟩ := words_ok.place r.valid (le_refl _)
  have eq := Option.some.inj (l.symm.trans (r.write _ le_rfl))
  rw [←g.exec] at e g
  exact ⟨g,nz,_,z,e,r.valid,eq,j⟩
end R5ZRaiseHighY
