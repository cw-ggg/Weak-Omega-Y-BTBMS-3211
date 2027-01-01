import R5ZRaiseJointYWalk
import R5ZRaiseJointYPrice
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRaiseJointY
open R5Z R5ZZoneYRun R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZYZone R5Z.Cantor
open R5Z.Letter (Word Blocks Double Admissible)
open R5ZRenameY (Walk)
variable {R : Word → Word → Prop} {f : Word → Option Word} {w z u v d : Word}
variable {ds es xs ys bs : Blocks} {b c : Books}

def Available (R : Word → Word → Prop) (f : Word → Option Word) (ys : Blocks) :=
  ∀ x ∈ Codec.words.directory ys, ∃ y, f x = some y ∧ R x y

theorem Available.used (l : Available R f ys) (k : names w ⊆ ys) {x y : Word} (a : Used w f x y) : R x y := by
  obtain ⟨m,n⟩ := a
  obtain ⟨_,h,p⟩ := member_directory.mp m
  obtain ⟨_,r,t⟩ := l _ (member_directory.mpr ⟨_,k h,p⟩)
  rwa [Option.some.inj (n.symm.trans r)]

theorem move (h : Increasing Y.score Y.score R) (l : Available R f ys) (a : Internal w)
    (k : names w ⊆ ys) : ∃ z, rename f w = some z ∧ Internal z ∧ Walk R [1,2] w z := by
  obtain ⟨z,e⟩ := (rename_defined (w:=w) (f:=f)).mpr (by
    intro x m;obtain ⟨_,p,q⟩ := member_directory.mp m
    obtain ⟨_,r,_⟩ := l _ (member_directory.mpr ⟨_,k p,q⟩);exact ⟨_,r⟩)
  exact ⟨_,e,R5ZRenameYFull.internal a (R5ZRenameY.restrict h (fun _ _ => l.used k)) e,
    R5ZRenameY.walk a h (fun _ _ => l.used k) e⟩

theorem move_all (h : Increasing Y.score Y.score R) (l : Available R f ys) (a : LettersOK ds)
    (k : ds.flatMap names ⊆ ys) : ∃ es, ds.mapM (rename f) = some es ∧ LettersOK es ∧
    List.Forall₂ (Walk R [1,2]) ds es := by
  induction ds with
  | nil => exact ⟨[],rfl,a,.nil⟩
  | cons d ds ih =>
    rw [List.flatMap_cons] at k
    obtain ⟨e,p,i,t⟩ := move h l (a d List.mem_cons_self) (fun _ m => k (List.mem_append_left _ m))
    obtain ⟨es,g,u,r⟩ := ih (fun _ m => a _ (.tail _ m)) (fun _ m => k (List.mem_append_right _ m))
    exact ⟨_,by rw [List.mapM_cons,p,g];rfl,List.forall_mem_cons.mpr ⟨i,u⟩,.cons t r⟩

theorem all_unique (h : Increasing Y.score Y.score R) (p : List.Forall₂ (Walk R [1,2]) ds es)
    (q : List.Forall₂ (Walk R [1,2]) ds bs) : es = bs := by
  induction p generalizing bs with
  | nil => cases q;rfl
  | cons k _ ih => cases q with | cons g r => exact congrArg₂ List.cons (unique h k g) (ih r)

theorem walk_v (h : Increasing Y.score Y.score R) (l : Available R f ys) (a : Internal (4::v))
    (k : names (4::v) ⊆ ys) : ∃ z, Walk R anchor v z := by
  obtain ⟨_,p,_⟩ := move h l a k
  obtain ⟨zs,m,_⟩ := Option.map_eq_some_iff.mp p
  have b := R5ZRenameY.pairs a h (fun _ _ => l.used k) m
  obtain ⟨g,e,r,y⟩ := actual a false
  obtain rfl := (List.cons.inj y).2
  rw [names,e] at b
  exact ⟨_,R5ZRenameY.walk_legal r b⟩

/-- 字母目录只是可用表的子集，既不按字母压名，也不要求像下标连续。 -/
theorem read_rename (h : Increasing Y.score Y.score R) (l : Available R f ys)
    (s : Stage w u v ys xs) (a : Frame u v xs ds) (p : rename f (4::u) = some (4::z)) :
    raisedLetters (base z) = (topped v ds).mapM (rename f) := by
  have i := (R5ZRaisedInsideY.cap_ok s).1
  have r := R5ZRaiseTagsY.price_list s a.paired i
  obtain ⟨v',b⟩ := walk_v h l i (fun _ m => by rw [r];exact List.mem_append_left _ m)
  have ok : LettersOK ds := fun _ m => R5ZYFirst.native_iff.mp ((pairs a.paired).2.2.2.1 _ m)
  obtain ⟨es,_,j,q⟩ := move_all h l ok (fun _ m => by rw [r];exact List.mem_append_right _ m)
  have t := attach b (fun _ m => (by decide : 6 < 7).trans (a.high.1 _ m)) (blocks q ok j)
    (stop (R5ZRaiseImageY.all_pairs ok).1) (stop (R5ZRaiseImageY.all_pairs j).1)
  rw [(pairs a.paired).2.1,←a.eq] at t
  have r₀ := R5ZRenameY.walk (R5ZRaisedInsideY.internal s) h (fun _ _ => l.used (w:=4::u) (by rw [s.values_eq];exact List.Subset.refl _)) p
  obtain rfl := (List.cons.inj (unique h r₀ (.keep (m:=2) rfl (by decide) t))).2
  obtain ⟨bs,e,_,g⟩ := move_all h l (ds:=topped v ds)
    (fun _ m => R5ZYFirst.native_iff.mp (a.native (fun _ => i) _ m))
    (fun _ m => (R5ZRaiseTagsY.price_mem s a i).mp m)
  rw [e,all_unique h g (topped_walk h b a.high.1 q),base,←List.append_assoc]
  exact read_append (b.above a.high.1) (fun _ m => R5ZRaiseImageY.rise (j _ m))

theorem available (s : Stage w u v ys xs) (e : Extension (book w) c) :
    Available (TaggedMap (book w) c) (relabel (book w) c) ys := by
  intro x m;rw [s.directory_eq] at m
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨j,b⟩ := e.total (List.mem_range.mp h)
  have t : TaggedMap (book w) c (Codec.words.tag i) (Codec.words.tag j) := ⟨_,_,rfl,rfl,b⟩
  exact ⟨_,t.exec,t⟩

variable {zs : Blocks}
theorem reread (s : Stage w u v ys xs) (e : Extension (book w) c)
    (q : List.Forall₂ (Charged c) (trees w) zs) (p : lifted w zs = base z) :
    R5ZRaiseImageY.Upper z ∧ extractZones (base z) = clear (atHead true w) zs ∧
    names (4::z) = zs := by
  have t := lift_rename s e q;rw [p] at t
  have j : names (4::u) ⊆ ys := by rw [s.values_eq];exact List.Subset.refl _
  have i : Internal (4::z) := R5ZRenameYFull.internal (R5ZRaisedInsideY.internal s)
    (R5ZRenameY.restrict e.increasing (fun _ _ => (available s e).used j)) t
  have a := charged s.head.1 q
  have k : (values (atHead true w)).length = zs.length := by
    rw [←(projections _).2,List.length_map];exact a.length_eq
  have live (x) (m : x ∈ zs) : Point x ∧ x ≠ [] := by
    obtain ⟨_,_,b⟩ := Table.memberRight a m;exact ⟨b.point,b.2.1⟩
  have nz : ∀ x ∈ zs, x ≠ [] := fun _ m => (live _ m).2
  have fit := fits_pos k (fun _ m => (live _ m).1) nz
  obtain ⟨g,r,b,m⟩ := actual s.head.1 true
  obtain ⟨_,d,h⟩ := s.head.2
  rw [(List.cons.inj (d.symm.trans m)).2] at h
  rw [r] at fit
  obtain ⟨y,x,_⟩ := transfer b (ys:=zs) fit (u:=[1,2,4]) (fun _ _ _ _ => rfl) nz
  have hi := high_clear b (ys:=zs) fit nz (by decide) h
  have eq : z = render (clear g zs) := List.append_cancel_left (as:=anchor) (by rw [←show base z = anchor ++ z from rfl,←p,lifted,r];rfl)
  have scan := scanned x y hi (n:=0) (by simp [Outer.Y.hidden])
  have f : extractZones (base z) = clear (atHead true w) zs := by
    rw [eq,r];change atHead false (4 :: render (clear g zs)) = front (clear g zs)
    rw [at_four,y.scan le_rfl]
  exact ⟨⟨i,eq.symm ▸ hi,eq.symm ▸ scan⟩,f, (congrArg values f).trans (clear_values k)⟩

theorem back (i : Internal w) (q : List.Forall₂ (Charged c) (trees w) zs)
    (f : extractZones (base z) = clear (atHead true w) zs) (y : names (4::z) = zs)
    (a : bs = [] ∨ Admissible bs) (p : raisedRestore bs = base z) : demote c bs = some w := by
  change values (extractZones (base z)) = zs at y
  rw [demote,rejoin a,p,y,unprice q,Option.map_some,f,installTrees,clear_update]
  have r : (trees w).map (writeAt (fuel zs)) = packets (atHead true w) := by
    rw [trees,List.map_map]
    exact (List.map_congr_left (g:=id) (by
      rintro ⟨ds,u⟩ b;exact (real_packet i b).1.write (fuel_ok (unprice q) (List.mem_map.mpr ⟨_,b,rfl⟩)))).trans (List.map_id _)
  rw [r,update_same];exact congrArg some (install_promoted i)

end R5ZRaiseJointY
