import R5ZStableEntryYDomain
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZStableEntryY
open R5Z R5Z.Cantor R5ZHeadWF R5ZZoneYRun R5ZTreeY R5ZYZone R5ZRaisedY R5ZStableY
open R5Z.Letter hiding Stop High Scan
open BTBMS (Forest)
open R5Z.Cantor.Codec (words forests words_ok forests_ok word_ready forest_ready)
variable {w : Word}

theorem below_finite (f : yFace.Fin w) {x : Word} (m : x ∈ names w) :
    ∃ a, x = Y.raw a ∧ ∃ i, x < words.tag i := by
  obtain ⟨a,rfl⟩ := native_names f.1.1 _ m
  have t := small f _ m
  rw [Y.read] at t
  obtain ⟨n,l⟩ := Ordinal.lt_iSup_iff.mp t
  obtain ⟨z,g,k⟩ := Small.nativeY n
  refine ⟨a,rfl,n,?_⟩
  change Y.raw z = words.tag n at g
  change Y.rank z = Small.score n at k
  rw [← g];apply (Named.words_order a z).mp;rw [k]
  exact l.trans (OneY.PairPTO.epsilonAbove_lt _)

theorem swap_names (f : yFace.Fin w) : ∃ bs : List Forest,
    (names w).mapM (words.changeSmall forests) = some bs ∧
    bs.mapM (forests.changeSmall words) = some (names w) ∧
    (supportLeaves w).mapM (words.moveSmall forests) = some (forests.directory bs) ∧
    (forests.directory bs).mapM (forests.moveSmall words) = some (supportLeaves w) ∧
    List.Forall₂ (fun x y => ∃ a b, x = Y.raw a ∧ y = B.raw b ∧ B.rank b = Y.rank a) (names w) bs := by
  have n := native_names f.1.1
  have k := small f
  have h : ∃ bs : List Forest, (names w).mapM (words.changeSmall forests) = some bs ∧
      bs.mapM (forests.changeSmall words) = some (names w) ∧
      List.Forall₂ (fun x y => ∃ a b, x = Y.raw a ∧ y = B.raw b ∧ B.rank b = Y.rank a) (names w) bs := by
    generalize names w = xs at n k ⊢
    induction xs with
    | nil => exact ⟨[],rfl,rfl,.nil⟩
    | cons x xs ih =>
      obtain ⟨ys,r,t,z⟩ := ih (fun _ m => n _ (.tail _ m)) (fun _ m => k _ (.tail _ m))
      obtain ⟨a,rfl⟩ := n x List.mem_cons_self
      have l := k _ List.mem_cons_self
      rw [Y.read] at l
      obtain ⟨b,e,j,g,_⟩ := words_ok.change_value forests_ok l
      exact ⟨B.raw b :: ys,by rw [List.mapM_cons,e,r];rfl,by rw [List.mapM_cons,g,t];rfl,
        .cons ⟨a,b,rfl,rfl,j⟩ z⟩
  obtain ⟨bs,r,t,z⟩ := h
  have u : Codec.Keeps Y B Small.moveY := by
    intro x y p
    obtain ⟨i,e,rfl⟩ := Option.map_eq_some_iff.mp p
    obtain rfl : x = words.tag i := Small.weak_iff.mp e
    exact (words_ok.tag i).trans (forests_ok.tag i).symm
  have v : (names w).mapM (words.move forests Small.moveY) = some bs := by
    rw [← r];apply Table.map_same
    intro x m
    obtain ⟨a,rfl⟩ := n x m
    have l := k _ m;rw [Y.read] at l
    obtain ⟨_,_,y,b,_⟩ := words_ok.integer l
    obtain ⟨c,_,_,q⟩ := forests_ok.realize b
    rw [words_ok.materialize forests_ok y q]
    apply forests_ok.apply_move
    apply (y.reverse.compose q).sub
    rintro _ _ ⟨i,rfl,rfl⟩
    exact (Small.move_iff.mpr ⟨i,rfl,rfl⟩)
  have c : (supportLeaves w).mapM (words.moveSmall forests) = some (forests.directory bs) := by
    rw [←word_ready.aligned forest_ready n u v];apply Table.map_same
    intro x m
    obtain ⟨i,rfl⟩ := f.2 x m
    exact (words_ok.move_tag forests i).trans (Small.move_iff.mpr ⟨i,rfl,rfl⟩).symm
  refine ⟨bs,r,t,c,Table.reverse_map c ?_,z⟩
  intro x m y p
  obtain ⟨i,rfl⟩ := f.2 x m
  rw [←Option.some.inj ((words_ok.move_tag forests i).symm.trans p)]
  exact forests_ok.move_tag _ _

theorem swap_trees (f : yFace.Fin w) (h : stable w = true) :
    ∃ rs : List (Named Forest Forest),
      Named.across words forests (fun _ => none) (words.moveSmall forests) w.length (trees w) = some rs ∧
      Named.Admissible B w.length rs ∧ Named.SmallTails B rs ∧
      Named.across forests words (fun _ => none) (forests.moveSmall words) w.length rs = some (trees w) ∧
      Named.Equivalent words Y forests B (book w) (Named.books forests w.length rs) (trees w) rs := by
  have a := R5ZTreeY.input f.1.1
  have k := (plain f.1 h).2
  have q : Named.SmallTails Y (trees w) := by
    rw [k.1];intro x m
    obtain ⟨t,r,g⟩ := List.mem_flatMap.mp m
    obtain ⟨y,s,rfl⟩ := List.mem_map.mp r
    obtain rfl : x = y := List.mem_singleton.mp g
    exact small f _ s
  have p : Named.Rising (fun _ : Word => (none : Option Forest)) (book w).high := by
    rw [k.2.1];intro _ m;contradiction
  obtain ⟨rs,e⟩ := (Named.finite_domain word_ready forest_ready Named.words_order Named.forests_order a q p).mpr (by
    intro x m
    rw [k.1] at m
    obtain ⟨_,v,z⟩ := List.mem_flatMap.mp m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp v;contradiction)
  obtain ⟨b,d,_,i,_,z⟩ := Named.finite_exchange word_ready forest_ready Named.words_order Named.forests_order a q p
    (f':=fun _ => none) (by intro _ _ _ j;contradiction) e
  exact ⟨rs,e,b,d,i,z⟩
end R5ZStableEntryY
