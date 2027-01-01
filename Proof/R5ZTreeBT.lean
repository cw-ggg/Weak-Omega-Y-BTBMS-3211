import R5ZTreeBTPromote
set_option maxHeartbeats 1800000
namespace R5ZTreeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {d e h j v : Forest} {c : Column} {cs ds bs : List Column} {r p n : ℕ} {w : Layer}
variable {s t a b : T} {es : List Forest}

open R5Z.Cantor.Codec (forests forest_ready)

theorem input (u : Supplied d) : Named.Input B (width d+1) [tree d] := (admissible u).toInput

theorem input_packets (u : Supplied d) : Named.Input B (depth d) (packets d) :=
  (admissible_packets u).toInput

theorem inverse_packet (g : Shape t) (b : Named.height t ≤ n) : packet (back n t) = t := by
  rw [back_eq b,g.inverse]

theorem packet_graph (u : Supplied d) (m : w ∈ (R5ZZoneBTRun.lifted d).2) :
    packet w = t ↔ Shape t ∧ Named.height t ≤ depth d ∧ back (depth d) t = w := by
  constructor
  · rintro rfl
    have b := depth_spec u m
    exact ⟨(prepared u m).shape,b,by rw [back_eq b,(prepared u m).back]⟩
  rintro ⟨s,b,rfl⟩;exact inverse_packet s b

theorem packet_real (q : ∀ e ∈ w.kids, Supplied e ∧ ∀ j ∈ Named.heads (tree e), RealHead j) :
    ∀ j ∈ Named.heads (packet w), RealHead j := by
  obtain ⟨es,v⟩ := w
  change ∀ e ∈ es, _ at q
  induction es with
  | nil => exact fun _ m => (List.not_mem_nil m).elim
  | cons e es ih =>
    obtain ⟨⟨p,a⟩,r⟩ := List.forall_mem_cons.mp q
    rw [tree_eq p.1] at a;rw [packet_cons p.1]
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact a _ (.head _)
    rcases List.mem_append.mp m with m|m
    · exact a _ (.tail _ (List.mem_append_left _ m))
    exact ih r j m

theorem all_real (u : Supplied d) : ∀ j ∈ Named.heads (tree d), RealHead j := by
  induction d using (measure width).wf.induction with
  | h d ih =>
    rw [tree_eq u.1];intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact real_head u
    change j ∈ Named.heads (packet (layer d)) ++ [] at m
    rw [List.append_nil] at m
    apply packet_real _ j m
    intro e k
    have v := ((children u).2.2 _ k).1
    exact ⟨v,ih _ (shorter (pos (block_head u.1)) k) v⟩

theorem book_real (u : Supplied d) (m : h ∈ (book d).high) : RealHead h := by
  have g := (Named.covers forest_ready (input_packets u)).high h
  obtain ⟨t,k,q⟩ := List.mem_flatMap.mp (g.mp m)
  obtain ⟨w,l,rfl⟩ := List.mem_map.mp k
  apply packet_real _ h q
  intro e a
  have b := (supplied_packets u l).2.1 e a
  exact ⟨b,all_real b⟩

theorem packet_order {v : Layer} (u : Supplied d) (q : Supplied e)
    (i : w ∈ (R5ZZoneBTRun.lifted d).2) (j : v ∈ (R5ZZoneBTRun.lifted e).2) (l : p < r) :
    Named.Before (packet w) (packet v) ↔ board (putLayer r p w) < board (putLayer r p v) := by
  have a := prepared u i;have b := prepared q j
  rw [before_iff a.shape b.shape l,a.back,b.back]

theorem tree_inj (u : Supplied d) (q : Supplied e) : tree d = tree e ↔ d = e := by
  refine ⟨fun eq => ?_,congrArg tree⟩
  have a := (data u).pack_tree (le_max_left (width d+1) (width e+1))
  rw [eq,(data q).pack_tree (le_max_right _ _)] at a;exact a.symm
end R5ZTreeBT
