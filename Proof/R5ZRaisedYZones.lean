import R5ZTreeY
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZRaisedY
open R5Z R5Z.Cantor R5Z.Letter R5Z.Letter.SupportY R5ZZoneYRun R5ZTreeY
variable {w pre u v : Word} {ys ds : Blocks} {g : Zones} {m : ℕ}

def clear (g : Zones) (ys : Blocks) := update g (ys.map (fun y => ([],y)))

theorem clear_values (l : (values g).length = ys.length) : values (clear g ys) = ys := by
  induction g generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp l.symm).symm
  | cons c g ih =>
    cases c with
    | keep => exact ih l
    | hole =>
      cases ys with
      | nil => contradiction
      | cons y ys => exact congrArg (List.cons y) (ih (Nat.succ.inj l))

theorem clear_update (g : Zones) (ys : Blocks) (ps : List Packet) :
    update (clear g ys) ps = update g ps := by
  induction g generalizing ys ps with
  | nil => rfl
  | cons c g ih =>
    cases c with
    | keep => exact congrArg (List.cons _) (ih ys ps)
    | hole => cases ys with
      | nil => exact congrArg (List.cons _) (ih [] ps.tail)
      | cons _ ys => exact congrArg (List.cons _) (ih ys ps.tail)

theorem live (z : Legal true pre g) (y : Cell.hole m [] [] ∈ g) : False := by
  induction z with
  | nil => contradiction
  | keep _ _ _ ih => exact ih (by simpa using y)
  | hole a _ _ _ ih =>
    rcases List.mem_cons.mp y with b | y
    · cases b;exact a.live rfl (by rfl)
    exact ih y

theorem positive (i : R5ZYZone.Internal w) (a : Named.demote Codec.words
    (Named.books Codec.words w.length (trees w)) ys = some (trees w)) :
    (values (atHead true w)).length = ys.length ∧ ∀ y ∈ ys, y ≠ [] := by
  have f := Table.map_iff.mp a
  constructor
  · have e := f.length_eq
    rw [trees,List.length_map,←List.length_map (f:=Prod.snd) (as:=packets (atHead true w)),(projections _).2] at e
    exact e.symm
  rintro _ mem rfl
  obtain ⟨t,m,e⟩ := Table.memberLeft f mem
  have h : Named.demoteOne Codec.words (Named.books Codec.words w.length (trees w)) [] =
      some (.tail []) := rfl
  obtain rfl := Option.some.inj (e.symm.trans h)
  obtain ⟨⟨ds,v⟩,p,k⟩ := List.mem_map.mp m
  have b := (real_packet i p).1
  change forest ds v = _ at k
  rw [k] at b
  cases b with
  | tail =>
    obtain ⟨m,j⟩ := member.mp p
    obtain ⟨g,l,z,_⟩ := actual i true
    rw [l] at j
    exact live (m:=m) z (by simpa [front] using j)

theorem owner_lower {x y : ℕ} (o : owner pre x = some m) (a : m < y) (b : y ≤ x) :
    owner pre y = some m := by
  obtain ⟨_,r,t,k,z⟩ := List.find?_eq_some_iff_append.mp o
  exact List.find?_eq_some_iff_append.mpr ⟨decide_eq_true a,r,t,k,fun i h => by
    have := z i h;simp at this ⊢;omega⟩

theorem transfer (h : Legal true pre g) (f : Fits g ys) (e : Agree pre u (render g))
    (nz : ∀ y ∈ ys, y ≠ []) :
    Legal false u (clear g ys) ∧ Legal true u (clear g ys) ∧
    (∀ n, R5ZZoneYRun.Stop n (render g) → R5ZZoneYRun.Stop n (render (clear g ys))) := by
  induction h generalizing u ys with
  | nil => exact ⟨.nil _,.nil _,fun _ s => s⟩
  | @keep pre g x m o l _ ih =>
    rw [render_keep] at e
    obtain ⟨a,b,_⟩ := ih f (e.keep _) nz
    have k := (e x rfl x le_rfl).symm.trans o
    exact ⟨.keep k (lt_trans (Nat.lt_succ_self (m+1)) l) a,.keep k l b,fun _ s => s⟩
  | @hole pre g m ds v a o s _ ih =>
    cases ys with
    | nil => exact False.elim f
    | cons y ys =>
      rw [fits_cons] at f
      have q (p) : Valid p m [] y := ⟨by simp [Pieces],fun _ => rfl,f.1,
        fun _ => mt (empty_iff f.1 m).mp (nz _ List.mem_cons_self)⟩
      obtain ⟨b,⟨t,k⟩,_⟩ := a.data
      obtain ⟨c,⟨r,j⟩,_⟩ := (q false).data
      rw [render_hole,k,List.cons_append] at e
      rw [k] at b ih
      have d : leading m [] ≤ leading m ds := by change m+1 ≤ _;unfold leading;split <;> omega
      have o' := (e _ rfl _ d).symm.trans (owner_lower o (by exact Nat.lt_succ_self _) d)
      obtain ⟨z,z',l⟩ := ih f.2.2 ((show Agree pre u (leading m ds :: t) from e).hole b c s)
        (fun _ h => nz _ (.tail _ h))
      refine ⟨.hole (q false) o' (l _ s) z,.hole (q true) o' (l _ s) z',?_⟩
      intro n p
      change R5ZZoneYRun.Stop n (render (.hole m [] y :: clear g ys))
      rw [render_hole,j,List.cons_append]
      rw [render_hole,k,List.cons_append] at p
      simpa [R5ZZoneYRun.Stop] using (show leading m [] ≤ n from d.trans (p _ rfl))

def lifted (w : Word) (ys : Blocks) := install (clear (atHead true w) ys)

theorem reread (i : R5ZYZone.Internal w) (a : Named.demote Codec.words
    (Named.books Codec.words w.length (trees w)) ys = some (trees w)) (b : Codec.Native Y ys) :
    extractZones (lifted w ys) = clear (atHead true w) ys ∧
    values (extractZones (lifted w ys)) = ys ∧
    installTrees w.length (extractZones (lifted w ys)) (trees w) = w ∧
    ∃ g, Legal true [1,2,4] g ∧ Legal false [1,2,4] g ∧ lifted w ys = 1 :: 2 :: 4 :: render g := by
  obtain ⟨l,z⟩ := positive i a
  have f := fits_pos l b z
  obtain ⟨g,e,r,_⟩ := actual i true
  rw [e] at f
  obtain ⟨q,t,_⟩ := transfer r (ys:=ys) f (u:=[1,2,4]) (fun _ _ _ _ => rfl) z
  have k : lifted w ys = 1 :: 2 :: 4 :: render (clear g ys) := by rw [lifted,e];rfl
  have j : extractZones (lifted w ys) = clear (atHead true w) ys := by
    rw [k,e];change atHead false (4 :: render (clear g ys)) = front (clear g ys)
    rw [at_four,q.scan le_rfl]
  rw [j]
  exact ⟨rfl,clear_values l,by rw [installTrees,clear_update];exact (reassemble i).2,_,t,q,k⟩
end R5ZRaisedY
