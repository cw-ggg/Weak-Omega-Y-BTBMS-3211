import R5ZRaiseExactYBook
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZRaiseExactY
open R5Z R5Z.Cantor R5Z.Cantor.Codec R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZZoneYRun R5ZYZone
open R5Z.Letter (Word Blocks Sorted Admissible)
open R5ZRaiseHighY (Tables Full Candidate)
open R5ZRaiseJointY
variable {b c : Books} {w u z x : Word} {bs ds zs : Blocks}

/-- 借用上层带标签的纯普通头读取帽与 7 块，不需要反装头的许可。 -/
theorem read (i : Input b bs) (r : raisedRestore bs = base u) (e : Extension b c)
    (t : rename (relabel b c) (4::u) = some (4::z)) :
    Internal (4::z) ∧ raisedLetters (base z) = bs.mapM (rename (relabel b c)) ∧
      (∀ x, x ∈ supportLeaves (4::z) ↔ UsedTag b c x) := by
  obtain ⟨_,_,h,_,_,_,_,_,g,_⟩ := R5ZRaiseImageY.dense_inverse i.letters i.sorted ⟨_,i.full⟩
  obtain ⟨ys,a,v,xs,s⟩ := stage h
  obtain ⟨ds,k,m,_⟩ := R5ZRaisedInsideY.result s
  obtain rfl := (Prod.mk.inj (Option.some.inj (g.symm.trans m))).2
  obtain rfl := List.append_cancel_left (as:=anchor) (k.exec.2.symm.trans r)
  have d : Full b (words.directory ys) := by
    rw [←s.values_eq];change Full b (supportLeaves (4::a))
    rw [R5ZRaiseImageY.support i.letters i.sorted k.exec.2];exact i.full
  have l : Available (TaggedMap b c) (relabel b c) ys := by
    intro x j;rw [show words.directory ys = _ from d] at j
    obtain ⟨n,f,rfl⟩ := List.mem_map.mp j
    obtain ⟨j,y⟩ := e.total (List.mem_range.mp f)
    have q : TaggedMap b c (words.tag n) (words.tag j) := ⟨_,_,rfl,rfl,y⟩
    exact ⟨_,q.exec,q⟩
  have j : names (4::a) ⊆ ys := by rw [s.values_eq];exact List.Subset.refl _
  have o := R5ZRenameY.restrict e.increasing (fun _ _ => l.used j)
  have a₀ := R5ZRaisedInsideY.internal s
  refine ⟨R5ZRenameYFull.internal a₀ o t,read_rename e.increasing l s k t,?_⟩
  intro y
  rw [(renamed a₀ o t).2.2.2.2.1,UsedTag]
  simp only [Used,supportLeaves,s.values_eq,show words.directory ys = _ from d,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨_,⟨n,f,rfl⟩,p⟩
    rw [relabel,words_ok.index,Option.bind_some] at p
    obtain ⟨j,q,rfl⟩ := Option.map_eq_some_iff.mp p
    exact ⟨n,j,f,q,rfl⟩
  rintro ⟨n,j,f,q,rfl⟩;exact ⟨_,⟨n,f,rfl⟩,TaggedMap.exec ⟨n,j,rfl,rfl,q⟩⟩

/-- 实际新价装回后仍通过扫描，且价格列和原片逐格对齐。 -/
theorem scan (p : Candidate b bs w) (a : List.Forall₂ (Paid c) (packets (atHead true w)) zs)
    (i : Internal (4::z)) (t : lifted w zs = base z) :
    R5ZRaiseImageY.Upper z ∧ extractZones (base z) = clear (atHead true w) zs ∧
    names (4::z) = zs := by
  have k : (values (atHead true w)).length = zs.length := by
    rw [←(projections _).2,List.length_map];exact a.length_eq
  have live (x) (m : x ∈ zs) : Point x ∧ x ≠ [] := by
    obtain ⟨_,_,b⟩ := Table.memberRight a m;exact ⟨b.point,b.2.1⟩
  have nz : ∀ x ∈ zs, x ≠ [] := fun _ m => (live _ m).2
  have fit := fits_pos k (fun _ m => (live _ m).1) nz
  obtain ⟨g,r,b,m⟩ := p.scan
  obtain ⟨_,d,h⟩ := p.shape
  rw [(List.cons.inj (d.symm.trans m)).2] at h
  rw [r] at fit
  obtain ⟨y,x,_⟩ := transfer b (ys:=zs) fit (u:=[1,2,4]) (fun _ _ _ _ => rfl) nz
  have hi := high_clear b (ys:=zs) fit nz (by decide) h
  have eq : z = render (clear g zs) := List.append_cancel_left (as:=anchor) (by rw [←show base z = anchor ++ z from rfl,←t,lifted,r];rfl)
  have scan := scanned x y hi (n:=0) (by simp [Outer.Y.hidden])
  have f : extractZones (base z) = clear (atHead true w) zs := by
    rw [eq,r];change atHead false (4 :: render (clear g zs)) = front (clear g zs)
    rw [at_four,y.scan le_rfl]
  exact ⟨⟨i,eq.symm ▸ hi,eq.symm ▸ scan⟩,f, (congrArg values f).trans (clear_values k)⟩

theorem back (i : Candidate b ds w) (q : List.Forall₂ (Charged c) (trees w) zs)
    (f : extractZones (base z) = clear (atHead true w) zs) (y : names (4::z) = zs)
    (a : bs = [] ∨ Admissible bs) (p : raisedRestore bs = base z) : demote c bs = some w := by
  change values (extractZones (base z)) = zs at y
  rw [demote,rejoin a,p,y,unprice q,Option.map_some,f,installTrees,clear_update]
  have r : (trees w).map (writeAt (fuel zs)) = packets (atHead true w) := by
    rw [trees,List.map_map]
    exact (List.map_congr_left (g:=id) (by
      rintro ⟨ds,u⟩ b;exact (i.packets_ok _ b).1.write (fuel_ok (unprice q) (List.mem_map.mpr ⟨_,b,rfl⟩)))).trans (List.map_id _)
  obtain ⟨_,h,_,k⟩ := i.scan
  rw [r,update_same,h];exact congrArg some k.symm

end R5ZRaiseExactY
