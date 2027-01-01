import R5ZLiftRenameBTFill

/-! 普通换名保留升层骨架和同下标计价。此处只需要已供应的原块。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZLiftRenameBT
open BTBMS R5ZFan R5ZSupportBT R5ZZoneBTRun
open R5ZRenameBT (Related)
open R5ZTreeBT (T packet packets unpack Shape book depth promote raiseHead)
open R5ZBTZone (atoms)
open R5Z.Cantor (Named B Codec)
open R5Z.Cantor.Codec (forests forests_ok forest_ready)
open R5Z.Cantor.Queries.LiftRun (BBook)
variable {k : R5ZRenameBT.Map} {x y : Forest} {c : BBook} {ts : List T} {vs : List Layer}

theorem start_stacks : Stacks [none,some 0] [none,some 0] [some 0,some 1] id := by
  refine ⟨⟨fun _ _ => rfl,fun _ _ _ _ h => h⟩,rfl,?_,⟨0,rfl⟩,rfl,by rintro ⟨_,l⟩;simp at l,by decide⟩
  intro i l
  have j : i < 2 := l.lt
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact ⟨0,rfl⟩
  exact ⟨1,rfl⟩

theorem install (u : Supplied x) (h : R5ZRenameBT.On (atoms x) k)
    (r : R5ZRenameBT.Result (atoms x) k x y)
    (j : List.Forall₂ (Piece (Related (atoms x) k)) (lifted x).2 vs) :
    lifted y = ((lifted x).1,vs) := by
  obtain ⟨ds,a,b⟩ := fill (promo_safe u) start_stacks j
  have tail : R5ZStableBT.TailAlign (atoms x) k x.cols.tail ds := by
    refine restack (v:=[some 0,some 1]) (s:=[some 0,some 1]) (t:=[none,some 0]) (i:=0) (j:=0)
      (f:=id) (n:=1) (by simpa [skip] using a) rfl rfl (fun _ m => m) ?_
    intro i l
    have m : i < 2 := l.lt
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
  have eq := R5ZRenameBT.compare_all
    (fun _ _ _ _ p q => Related.lt h (R5ZBTZone.valid (R5ZBTMaterial.standard u)) p q)
    tail (root_link.push 1) (R5ZStableBT.tail_align u.1 r)
  obtain rfl := Tree.node.inj ((R5ZRenameBT.board_cmp.mpr eq).eq.mp rfl)
  unfold lifted extractZones
  rw [b];rfl

theorem restore_packets (u : Supplied x) (r : R5ZRenameBT.Result (atoms x) k x y)
    (a : Parallel (atoms x) k (book x) c)
    (e : Named.Equivalent forests B forests B (book x) c (packets x) ts) :
    (lifted y).1 = (lifted x).1 ∧ packets y = ts := by
  have rows := e.shared_rows forests_ok Named.forests_order (R5ZTreeBT.admissible_packets u)
  have aligned : List.Forall₂ (fun w t => Shape t ∧ Piece (Related (atoms x) k) w (unpack t))
      (lifted x).2 ts := by
    obtain ⟨l,j⟩ := List.forall₂_iff_get.mp (List.forall₂_map_left_iff.mp rows)
    refine List.forall₂_iff_get.mpr ⟨l,fun i p q => ?_⟩
    obtain ⟨_,h,g,_⟩ := j i p q
    have b := a.trees h g
    rw [(R5ZTreeBT.prepared u (List.get_mem _ ⟨i,p⟩)).back] at b
    exact b
  have pair : List.Forall₂ (Piece (Related (atoms x) k)) (lifted x).2 (ts.map unpack) := by
    apply List.forall₂_map_right_iff.mpr
    obtain ⟨l,g⟩ := List.forall₂_iff_get.mp aligned
    exact List.forall₂_iff_get.mpr ⟨l,fun i p q => (g i p q).2⟩
  have j := install u a.onS r pair
  refine ⟨by rw [j],?_⟩
  rw [packets,j];dsimp only
  rw [List.map_map];apply Eq.trans _ (List.map_id ts)
  apply List.map_congr_left
  intro t m
  obtain ⟨_,_,s,_⟩ := R5Z.Cantor.Table.memberRight aligned m
  exact s.inverse

theorem natural (u : Supplied x) (h : R5ZRenameBT.On (atoms x) k)
    (r : R5ZRenameBT.Result (atoms x) k x y) (v : Supplied y) :
    (book x).translate (rename k) k = some (book y) ∧ (lifted x).1 = (lifted y).1 ∧
    (packets x).mapM (Named.mapAt (rename k) (forests.rename k) (depth x)) = some (packets y) ∧
    promote x = promote y ∧ raiseHead x = raiseHead y := by
  obtain ⟨c,e,a⟩ := translate u h
  have p := R5ZTreeBT.admissible_packets u
  have q := R5ZTreeBT.admissible_packets v
  obtain ⟨us,_,l⟩ := Named.indexed forest_ready p.toInput
  obtain ⟨ts,j⟩ := l.realize forests_ok forests_ok a.tables
  have eq : Named.Equivalent forests B forests B (book x) c (packets x) ts :=
    ⟨a.tables.sizes,a.tables.counts,_,l,j⟩
  obtain ⟨b,rfl⟩ := restore_packets u r a eq
  have w : book y = c := j.exact_books forest_ready q.depth
  have same : promote x = promote y := by
    have d := l.budget_bound forests_ok p.depth
    change Named.promote forests (depth x) (packets x) = Named.promote forests (depth y) (packets y)
    rw [l.promote_eq forest_ready p.depth d,j.promote_eq forest_ready q.depth d]
    exact congrArg (fun n => forests.writeLayers n _ us) a.tables.sizes
  refine ⟨by rw [w];exact e,b.symm,eq.direct forests_ok forests_ok e p.depth,same,?_⟩
  rw [raiseHead,raiseHead,same]
  have t : pack x = pack y := by funext z;rw [pack,pack,b]
  rw [t]
end R5ZLiftRenameBT
