import R5ZRaiseImageYImage
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRaiseImageY
open R5Z R5Z.Letter R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZZoneYRun R5ZYZone
open R5Z.Cantor R5Z.Cantor.Codec
variable {u v w x : Word} {ds bs xs ys : Blocks} {n : ℕ}

def common (n : ℕ) : Books := ⟨[],(List.range n).map words.tag⟩

theorem validity (n : ℕ) : Table.Valid Y.score (common n).old := by
  have s : (common n).old.Pairwise (· < ·) :=
    List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun l => word_ready.tag_order l))
  have e : ∀ x ∈ (common n).old, Ordinal.omega0 ^ Y.score x = Y.score x := by
    intro x m;obtain ⟨i,_,rfl⟩ := List.mem_map.mp m;rw [words_ok.tag,Small.epsilon]
  exact ⟨s,e,fun x m y k => by simpa [Ylt] using ylt x y (e _ m) (e _ k)⟩

theorem tail_demote (p : Point v) (h : leaves (words.read v).term ⊆ (common n).old) :
    Named.demoteOne words (common n) v = some (.tail v) := by
  obtain ⟨z,rfl⟩ := p
  obtain ⟨a,k⟩ := Table.accepts_iff.mpr h
  have f := validity n
  have g := ChargeLabel.Valid.common f (words_ok.read z).1 k
  have o := (Table.compressed f (words_ok.read z).1 k).1
  have r : words.Encoded (Y.raw z) a := by
    apply (Across.change k).reverse.sub
    intro i x u
    obtain ⟨l,e⟩ := List.getElem?_eq_some_iff.mp ((Table.lookup f.order).mp u)
    rw [←e];simp [common]
  have e : (ChargeLabel.write (common n).old.length (.low (Cantor.parts a.term))).term = a.term := by
    rw [g.written];exact o.rebuild
  have y : words.Encoded (Y.raw z) (ChargeLabel.write (common n).old.length (.low (Cantor.parts a.term))) := by
    rw [Encoded,e];exact r
  refine Named.recover words_ok ⟨.tail k,?_⟩ g f (by simp [common]) le_rfl ?_
  · intro x m;obtain rfl := List.mem_singleton.mp m;exact ⟨_,rfl⟩
  rw [writeLayer,ChargeLabel.write_exact le_rfl];exact words_ok.build_tag y

theorem common_read (h : Upper u) (d : supportLeaves (4 :: u) ⊆ (common n).old) :
    Named.demote words (common n) (names (4 :: u)) = some (trees (4 :: u)) := by
  rw [tails h,Named.demote,Table.map_same (g:=fun x => (pure (Named.tail x) : Option Tree))
    (fun x m => tail_demote (native_names h.1 x m) (fun _ l => d (member_directory.mpr ⟨x,m,l⟩))),
    List.mapM_pure];rfl

theorem common_inverse (a : LettersOK bs) (k : Sorted bs) (d : R5ZRenameY.directory bs ⊆ (common n).old) :
    ∃ u, Upper u ∧ RealHead (4 :: u) ∧ (book (4 :: u)).high = [] ∧
      (book (4 :: u)).old = R5ZRenameY.directory bs ∧ raisedRestore bs = base u ∧
      raisedLetters (lifted (4 :: u) (names (4 :: u))) = some bs ∧
      (bs = [] ∨ Admissible bs) ∧ demote (common n) bs = some (4 :: u) := by
  obtain ⟨u,h,i,z,m,e,y,l,_⟩ := raw_inverse a k
  have p := admitted a k (fun x b => by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (d b);exact ⟨j,rfl⟩)
  have r := common_read h ((support a k e).symm ▸ d : supportLeaves (4 :: u) ⊆ (common n).old)
  refine ⟨u,h,i,z,m,e,l ▸ y,p,?_⟩
  rw [demote,rejoin p,e]
  change (Named.demote words (common n) (names (4 :: u))).map
    (installTrees (fuel (names (4 :: u))) (atHead false (4 :: u))) = _
  rw [r,Option.map_some,installTrees,←(ordinary h).2]
  have q : (trees (4 :: u)).map (writeAt (fuel (names (4 :: u)))) = packets (atHead true (4 :: u)) := by
    rw [trees,List.map_map]
    exact (List.map_congr_left (g:=id) (by
      rintro ⟨ds,v⟩ b;exact (real_packet h.1 b).1.write (fuel_ok r (List.mem_map.mpr ⟨_,b,rfl⟩)))).trans (List.map_id _)
  rw [q,update_same];exact congrArg some (install_promoted h.1)

theorem in_common : Tagged bs ↔ ∃ n, R5ZRenameY.directory bs ⊆ (common n).old := by
  unfold Tagged
  generalize R5ZRenameY.directory bs = xs
  constructor
  · intro f
    induction xs with
    | nil => exact ⟨0,List.Subset.refl _⟩
    | cons x xs ih =>
      obtain ⟨n,e⟩ := ih (fun _ l => f _ (.tail _ l))
      obtain ⟨i,rfl⟩ := f _ List.mem_cons_self
      refine ⟨n+i+1,?_⟩
      intro y m
      rcases List.mem_cons.mp m with rfl|m
      · exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
      obtain ⟨j,k,rfl⟩ := List.mem_map.mp (e m)
      exact List.mem_map.mpr ⟨j,List.mem_range.mpr ((List.mem_range.mp k).trans_le (by omega)),rfl⟩
  rintro ⟨_,e⟩ _ m
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (e m);exact ⟨j,rfl⟩
end R5ZRaiseImageY
