import R5ZFrontBoundNative
import R5ZCantorLiftFrontierAll
import R5ZStableBTImage
import R5ZRaiseJointBT

/-! 在只对真实输入升层时，按原编号留出全部低名，再接高名。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFrontBTGate
open BTBMS R5Z R5Z.Cantor R5ZZoneBTRun R5ZRaisedBT R5ZRaiseJointBT
open R5Z.Cantor.Codec (forests forests_ok forest_ready)
open R5ZTreeBT (T book packet)
variable {b c : Book} {t : T} {x f : Forest} {n : ℕ}

abbrev old (n : ℕ) := R5ZRaiseImageBT.labels n

def table (n : ℕ) (f : Forest) : Book := ⟨(book f).high,old n⟩

theorem validity (n : ℕ) : Table.Valid B.score (old n) := by
  have o : (old n).Pairwise (· < ·) :=
    List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun l => forest_ready.tag_order l))
  have e : ∀ x ∈ old n, Ordinal.omega0 ^ B.score x = B.score x := by
    intro x m;obtain ⟨i,_,rfl⟩ := List.mem_map.mp m;rw [forests_ok.tag,Small.epsilon]
  exact ⟨o,e,fun x m y k => by simpa using forest_ready.lt x y (e _ m) (e _ k)⟩

theorem old_mono {m : ℕ} (l : m ≤ n) : old m ⊆ old n := by
  intro _ h
  obtain ⟨i,k,rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr ((List.mem_range.mp k).trans_le l),rfl⟩

theorem old_sub (a : RealHead f) : (book f).old ⊆ supportLeaves f :=
  fun _ m => (R5ZRaiseTagsBT.support a.1).mpr (.inl m)

theorem padded (a : RealHead f) (p : supportLeaves f ⊆ old n) : Extension (book f) (table n f) := by
  have o : Named.BookOrder forests B (book f) := (batch a.1).run.1
  exact ⟨o,⟨forests_ok,Named.forests_order,validity n,o.high⟩,
    fun _ m => p (old_sub a m),List.Subset.refl _⟩

theorem old_slot {i : ℕ} (l : i < n) : Table.number (old n) (forests.tag i) = some i := by
  apply (Table.lookup (validity n).order).mpr
  simp [old,R5ZRaiseImageBT.labels,List.getElem?_map,List.getElem?_range l]

theorem low_slot {i j : ℕ} (a : RealHead f) (p : supportLeaves f ⊆ old n)
    (e : (book f).old[i]? = some (forests.tag j)) :
    relabel (book f) (table n f) (forests.tag i) = some (forests.tag j) := by
  have q := padded a p
  obtain ⟨l,m,h⟩ := List.mem_map.mp (p (old_sub a (List.mem_of_getElem? e)))
  obtain rfl := forests_ok.tag_inj h
  exact TaggedMap.exec ⟨_,_,rfl,rfl,q.low ((Table.lookup q.src.old.order).mpr e)
    (old_slot (List.mem_range.mp m))⟩

theorem high_slot {i : ℕ} (a : RealHead f) (p : supportLeaves f ⊆ old n)
    (e : (book f).high[i]? = some x) :
    relabel (book f) (table n f) (forests.tag ((book f).old.length+i)) = some (forests.tag (n+i)) := by
  have q := padded a p
  have r := (Table.lookup q.src.high).mpr e
  refine TaggedMap.exec ⟨_,_,rfl,rfl,?_⟩
  simpa only [table,old,R5ZRaiseImageBT.labels,List.length_map,List.length_range] using q.top r r
theorem assign_more {u : ChargeLabel.Layer} (e : Extension b c) (a : Named.Assigned forests b t u) :
    ∃ v, Named.Assigned forests c t v := by
  induction a with
  | tail p =>
    obtain ⟨_,h⟩ := Table.accepts_iff.mpr (fun _ m => e.old (Table.accepts_iff.mp ⟨_,p⟩ _ m))
    exact ⟨_,.tail h⟩
  | node h _ _ left right =>
    obtain ⟨_,l⟩ := left
    obtain ⟨_,r⟩ := right
    have k := e.high (List.mem_of_getElem? ((Table.lookup e.src.high).mp h))
    exact ⟨_,.node ((Table.lookup e.dst.high).mpr (List.getElem?_idxOf k)) l r⟩

theorem charge_more {w : Layer} (e : Extension b c) (p : Charged b w x)
    (ne : packet w ≠ R5ZTreeBT.nilT) : ∃ y, Charged c w y ∧ Positive y := by
  obtain ⟨_,_,a,v,_⟩ := p.price
  obtain ⟨u,k⟩ := assign_more e a.1
  have m : Named.Matched forests B c (packet w) u := ⟨k,a.2⟩
  have h := (e.dst.ordered m).mp ((e.src.ordered a).mpr v)
  obtain ⟨z,wz,r,_⟩ := forests_ok.place h le_rfl
  have back := Named.recover forests_ok m h e.dst.old e.dst.high le_rfl wz
  refine ⟨_,⟨p.ready,back,_,z,m,h,rfl,r⟩,?_⟩
  apply native_pos z
  intro em
  rw [show B.raw z = Tree.empty from em,R5ZTreeBT.empty] at back
  exact ne (Option.some.inj back.symm)

theorem mount_more {ds : List Forest} (g : encode f = some ds) (e : Extension (book f) c) :
    ∃ y, Raised c f y ∧ Readback (book f) c ds y := by
  have a := encoded g
  have aux {ls : List Layer} {xs : List Forest} (q : Paired (Charged (book f)) ls xs)
      (ne : ∀ w ∈ ls, packet w ≠ R5ZTreeBT.nilT) : ∃ ys, Paired (Charged c) ls ys := by
    induction q with
    | nil => exact ⟨[],.nil⟩
    | cons h _ ih =>
      obtain ⟨_,k⟩ := charge_more e h.1 (ne _ List.mem_cons_self)
      obtain ⟨_,l⟩ := ih (fun _ j => ne _ (.tail _ j))
      exact ⟨_,.cons k l⟩
  obtain ⟨_,r⟩ := aux a.paired a.run.nonempty
  obtain ⟨y,j,z⟩ := mount e.dst (encode_iff.mp g).1.1 r
  rw [pack,a.skeleton] at j
  exact ⟨y,z,reread a.input e a.paired r j⟩
end R5ZFrontBTGate
