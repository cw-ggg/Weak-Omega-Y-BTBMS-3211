import R5ZTipCompressRun

namespace R5ZTipCompress
open R5Z.Cantor R5Z.Cantor.Named
open R5ZTipStruct (Grade Tip Packet Packed collect tails)
variable {X K : Type} [LinearOrder X] [LinearOrder K]
  {C : Codec X} {N : Names X} {m n : ℕ} {hs : List K} {t : Named K X} {x : X}
  {ts : List (Named K X)} {xs : List X} {key : Tip X → K} {as : List (Tip X)}
  {w : List (Packet X)} {F : Frame X} {zero body z : X}

structure Input (C : Codec X) (N : Names X) (key : Tip X → K) (n m : ℕ) (zero : X)
    (w : List (Packet X)) (ts : List (Named K X)) : Prop where
  shape : List.Forall₂ (Shape key) w ts
  data : Admissible N n ts
  bound : ∀ x ∈ ts.flatMap Named.values, Bounded C m x
  live : Named.tail zero ∉ ts
  sep : Separate key (collect w)

def Entry (C : Codec X) (N : Names X) (n : ℕ) (xs : List X) :=
  Codec.Native N xs ∧ ∀ x ∈ xs, N.score x < Small.limit ∧ (C.read x).budget + 1 ≤ n

theorem links_out (p : C.Ready N) (q : RawOrder N) (o : hs.Pairwise (· < ·))
    (a : ts.flatMap Named.heads ⊆ hs) (b : ∀ x ∈ ts.flatMap Named.values, Bounded C m x)
    (d : Admissible N n ts) :
    ∃ xs, List.Forall₂ (Link C N m hs) ts xs ∧ Codec.Native N xs ∧
      ∀ x ∈ xs, N.score x < Small.limit := by
  induction ts with
  | nil => exact ⟨[],.nil,by simp [Codec.Native],by simp⟩
  | cons t ts ih =>
    rw [List.flatMap_cons,List.append_subset] at a
    rw [List.flatMap_cons,List.forall_mem_append] at b
    have h := d.native
    unfold Codec.Native at h
    rw [List.flatMap_cons,List.forall_mem_append] at h
    obtain ⟨x,l,v,g⟩ := link_out p q o a.1 b.1 h.1 (d.ordered _ List.mem_cons_self)
    obtain ⟨xs,e,k,j⟩ := ih a.2 b.2
      ⟨⟨fun _ z => d.depth _ (.tail _ z),h.2⟩,fun _ z => d.ordered _ (.tail _ z)⟩
    exact ⟨x::xs,.cons l e,List.forall_mem_cons.mpr ⟨v,k⟩,List.forall_mem_cons.mpr ⟨g,j⟩⟩

theorem pack (p : C.Ready N) (q : RawOrder N) (k : Grade) (i : Input C N key n m zero w ts)
    (empty : ∀ hs : List K, demoteOne C (book C m hs) zero = some (.tail zero))
    (mount : ∀ xs, xs.length = w.length → Codec.Native N xs → zero ∉ xs →
      ∃ h, F.install body xs = some h ∧ F.body h = body ∧ F.values h = xs) :
    ∃ h as, Packed (codec C F key n) m k body w h as ∧
      as.Pairwise (fun a b => key a < key b) ∧ Codec.Native N (F.values h) ∧
      (∀ x ∈ F.values h, N.score x < Small.limit) ∧ zero ∉ F.values h ∧
      List.Forall₂ (Link C N m (as.map key)) ts (F.values h) := by
  obtain ⟨as,_,o,c⟩ := alphabet_exists i.sep
  have a : ts.flatMap Named.heads ⊆ as.map key := by
    rw [← (shape_data i.shape).1]
    exact List.map_subset _ (fun h g => (c h).mpr g)
  obtain ⟨xs,e,d,r⟩ := links_out p q o a i.bound i.data
  have live : zero ∉ xs := by
    intro v
    obtain ⟨t,g,f⟩ := Table.memberLeft (Table.map_iff.mp (run_links p o e i.data.depth).2) v
    rw [empty] at f
    exact i.live (Option.some.inj f.symm ▸ g)
  obtain ⟨h,u,y,j⟩ := mount xs (e.length_eq.symm.trans i.shape.length_eq.symm) d live
  refine ⟨h,as,packed p F k o c i.shape i.data.depth e u y j,List.pairwise_map.mp o,?_⟩
  rw [j];exact ⟨d,r,live,e⟩

theorem links_in (p : C.Ready N) (o : hs.Pairwise (· < ·)) (d : Entry C N n xs)
    (cap : ∀ i, m+i ∈ indices C xs → i < hs.length) :
    ∃ ts, List.Forall₂ (Link C N m hs) ts xs ∧ (∀ t ∈ ts, t.height ≤ n) ∧
      ts.flatMap Named.heads ⊆ hs := by
  induction xs with
  | nil => exact ⟨[],.nil,by simp,List.nil_subset _⟩
  | cons x xs ih =>
    obtain ⟨v,b⟩ := d
    unfold Codec.Native at v
    rw [List.forall_mem_cons] at v b
    obtain ⟨a,rfl⟩ := v.1
    obtain ⟨l,h⟩ := b.1
    rw [N.read] at l
    obtain ⟨t,e,r,k⟩ := link_in p o a l
      (fun i g => cap _ ((indices_mem _).mpr ⟨_,List.mem_cons_self,g⟩))
    obtain ⟨ts,u,z,j⟩ := ih ⟨v.2,b.2⟩ (by
      intro i g
      obtain ⟨y,f,w⟩ := (indices_mem _).mp g
      exact cap _ ((indices_mem _).mpr ⟨y,.tail _ f,w⟩))
    exact ⟨t::ts,.cons e u,List.forall_mem_cons.mpr ⟨r.trans h,z⟩,List.append_subset.mpr ⟨k,j⟩⟩

theorem unpack (p : C.Ready N) (k : Grade) (d : Entry C N n (F.values z))
    (back : F.install (F.body z) (F.values z) = some z)
    (order : as.Pairwise (fun a b => key a < key b))
    (high : ∀ i, m ≤ i → (i ∈ (codec C F key n).headLeaves z ↔ i < m+as.length)) :
    ∃ w, Packed (codec C F key n) m k (F.body z) w z as := by
  have o : (as.map key).Pairwise (· < ·) := List.pairwise_map.mpr order
  have a (i : ℕ) : m+i ∈ indices C (F.values z) ↔ i < (as.map key).length := by
    rw [List.length_map,← Nat.add_lt_add_iff_left (k:=m)];exact high _ (by omega)
  obtain ⟨ts,e,b,r⟩ := links_in p o d (fun i => (a i).mp)
  obtain ⟨w,s,g⟩ := shape_exists r
  refine ⟨w,packed p F k o (fun h => ⟨?_,fun l => g l⟩) s b e back rfl rfl⟩
  intro j
  obtain ⟨i,l,rfl⟩ := List.mem_iff_getElem.mp j
  obtain ⟨y,u,f⟩ := (links_high p o e i).mp ((a i).mpr (by simpa using l))
  rw [← (shape_data s).1] at u
  obtain ⟨t,v,rfl⟩ := List.mem_map.mp u
  rw [List.getElem?_map,List.getElem?_eq_getElem l,Option.map_some] at f
  exact separate_sorted o _ (List.getElem_mem l) _ (g v) (Option.some.inj f) ▸ v
end R5ZTipCompress
