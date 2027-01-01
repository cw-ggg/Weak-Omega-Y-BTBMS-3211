import R5ZTreeBTLex
set_option maxHeartbeats 1800000
namespace R5ZTreeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {d e h j v : Forest} {c : Column} {cs ds bs : List Column} {r p n : ℕ} {w : Layer}
variable {s t a b : T} {es : List Forest}

open R5Z.Cantor.Named (Before Ordered Next heads)
variable {x : Cut} {o z : ColAddr} {q : ℕ}

structure Read (d : Forest) : Prop where
  block : DoubleBlock d
  shape : Shape (packet (layer d))
  back : unpack (packet (layer d)) = layer d
  join : R5ZTreeBT.join (head d) (layer d) = d

namespace Read

theorem clean (u : Read d) : CleanHead (head d) := clean_head u.block

theorem single (u : Read d) : R5ZTreeBT.join (head d) (unpack (packet (layer d))) = d := by rw [u.back,u.join]

theorem lexical (u : Read d) (v : Read e) : d < e ↔
    head d < head e ∨ head d = head e ∧ Before (packet (layer d)) (packet (layer e)) := by
  have t := single_lt u.clean v.clean u.shape v.shape
  rw [u.single,v.single] at t;exact t

theorem mono (u : Read d) (v : Read e) (g : d ≤ e) : head d ≤ head e := by
  rcases g.eq_or_lt with rfl|l
  · exact le_rfl
  exact ((u.lexical v).mp l).elim le_of_lt (fun t => t.1.le)

theorem next (u : Read d) (v : Read e) (g : d ≤ e) (t : T) :
    Next (head e) (packet (layer e)) (.node (head d) (packet (layer d)) t) := by
  rcases g.eq_or_lt with rfl|l
  · exact .inr ⟨rfl,.inl rfl⟩
  exact ((u.lexical v).mp l).imp_right fun y => ⟨y.1,.inr y.2⟩

theorem pack_tree (u : Read d) (l : width d+1 ≤ n) : pack n (tree d) = d := by
  have h := (height_tree u.block).trans l
  rw [tree_eq u.block] at h ⊢;rw [pack_eq h,u.single]

theorem tree_shape (u : Read d) : Shape (tree d) := by
  rw [tree_eq u.block];exact .node u.clean u.shape (.tail (.inl rfl))
end Read

structure Data (d : Forest) : Prop extends Read d where
  ordered : Ordered (packet (layer d))
  capped : ∀ k ∈ heads (packet (layer d)), k ≤ head d
  native : Codec.Native B (Named.values (packet (layer d)))

structure Ready (w : Layer) : Prop where
  shape : Shape (packet w)
  back : unpack (packet w) = w
  ordered : Ordered (packet w)
  native : Codec.Native B (Named.values (packet w))
  bound : ∀ k ∈ heads (packet w), ∃ d ∈ w.kids, k ≤ head d

theorem ready (l : Desc w.kids) (b : Native w.val) (f : ∀ e ∈ w.kids, Data e) : Ready w := by
  obtain ⟨es,v⟩ := w
  change Desc es at l;change Native v at b;change ∀ e ∈ es, Data e at f
  induction es with
  | nil =>
    obtain ⟨a,rfl⟩ := b
    have pos : Base a.val.val := or_iff_not_imp_left.mpr (native_pos a)
    refine ⟨.tail pos,rfl,.tail _,?_,fun _ m => (List.not_mem_nil m).elim⟩
    intro v m;obtain rfl := List.mem_singleton.mp m;exact ⟨a,rfl⟩
  | cons d es ih =>
    obtain ⟨u,g⟩ := List.forall_mem_cons.mp f
    obtain ⟨x,y⟩ := List.pairwise_cons.mp l
    have r := ih y g
    have q := packet_cons u.block es v
    constructor
    · rw [q];exact .node u.clean u.shape r.shape
    · rw [q];change merge (head d) (unpack _) (unpack _) = _
      rw [r.back,merge,u.single]
    · rw [q];refine .node u.ordered r.ordered u.capped ?_
      cases es with
      | nil => exact trivial
      | cons e es =>
        have z := g e (.head _)
        rw [packet_cons z.block];exact z.next u.toRead (x _ (.head _)) _
    · rw [q];intro v' m
      exact (List.mem_append.mp m).elim (u.native v') (r.native v')
    rw [q];intro k m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,.head _,le_rfl⟩
    rcases List.mem_append.mp m with m|m
    · exact ⟨_,.head _,u.capped k m⟩
    obtain ⟨e,m,t⟩ := r.bound k m;exact ⟨e,.tail _ m,t⟩

theorem data_of_found (h : Strong x.val.val) (u : Found x d) : Data d := by
  induction d using (measure width).wf.induction with
  | h d ih =>
    obtain ⟨o,p,u⟩ := u
    obtain ⟨j,_,_,l⟩ := u.read
    have sub (e) (m : e ∈ (layer d).kids) : Data e :=
      ih e (shorter (pos (block_head u.block)) m) (u.kids m).1
    have b := ready (w:=layer d) l.2.2.1 (u.last h) sub
    have r : Read d := ⟨u.block,b.shape,b.back,j⟩
    refine ⟨r,b.ordered,?_,b.native⟩
    intro k m
    obtain ⟨e,f,g⟩ := b.bound k m
    exact g.trans ((sub _ f).mono r (u.kids f).2.le)

theorem data (u : Supplied d) : Data d := by
  obtain ⟨x,h,f⟩ := found u;exact data_of_found h f

theorem order (u : Supplied d) (v : Supplied e) : d < e ↔ Before (tree d) (tree e) := by
  rw [tree_eq u.1,tree_eq v.1,(data u).lexical (data v).toRead]
  constructor
  · rintro (k|⟨k,y⟩)
    · exact .head k
    rw [k];exact .kids y
  intro l
  generalize head d = a,head e = b,packet (layer d) = t,packet (layer e) = s at l ⊢
  cases l with
  | head k => exact .inl k
  | kids h => exact .inr ⟨rfl,h⟩
  | rest h => cases h with
    | low g => exact (lt_irrefl _ g).elim

theorem kids (u : Supplied d) : Desc (layer d).kids ∧ ∀ e ∈ (layer d).kids,
    DoubleBlock e ∧ Data e ∧ e < d ∧ head e ≤ head d := by
  obtain ⟨x,h,o,p,f⟩ := found u
  obtain ⟨_,_,_,l⟩ := f.read
  refine ⟨l.2.2.1,fun _ m => ?_⟩
  obtain ⟨y,k⟩ := f.kids m
  have a := data_of_found h y
  exact ⟨a.block,a,k,a.mono (data u).toRead k.le⟩

theorem pack_tree (u : Supplied d) : pack (width d+1) (tree d) = d := (data u).pack_tree le_rfl

theorem graph (u : Supplied d) (l : width d+1 ≤ n) : tree d = t ↔
    (∃ h s, t = .node h s nilT ∧ CleanHead h ∧ Shape s) ∧ Named.height t ≤ n ∧ pack n t = d := by
  constructor
  · rintro rfl
    have y := data u
    exact ⟨⟨_,_,tree_eq u.1,y.clean,y.shape⟩,(height_tree u.1).trans l,y.pack_tree l⟩
  rintro ⟨⟨h,s,rfl,k,a⟩,b,e⟩;rw [← e,tree_pack k a b]

theorem ordered (u : Supplied d) : Ordered (tree d) := by
  rw [tree_eq u.1];have y := data u;exact .node y.ordered (.tail _) y.capped trivial

theorem native_tree (u : Supplied d) : Codec.Native B (Named.values (tree d)) := by
  rw [tree_eq u.1];intro v m
  rcases List.mem_append.mp m with m|m
  · exact (data u).native _ m
  obtain rfl := List.mem_singleton.mp m
  obtain ⟨x,g⟩ := zero_native;exact ⟨x,g.symm⟩

theorem admissible (u : Supplied d) : Named.Admissible B (width d+1) [tree d] := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t m;obtain rfl := List.mem_singleton.mp m;exact height_tree u.1
  · rw [List.flatMap_singleton];exact native_tree u
  intro t m;obtain rfl := List.mem_singleton.mp m;exact ordered u
end R5ZTreeBT
