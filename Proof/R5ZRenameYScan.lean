import R5ZRenameYTable
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRenameY
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5Z.Cantor.Codec R5ZZoneYRun
open OmegaY.Expansion.Dynamics (Expr)
variable {x m n : ℕ} {a b c d u v w z t pre : Word} {G : Word → Word → Prop}
variable {f : Word → Option Word} {g : Zones}

theorem Walk.above (h : Walk G pre u v) (l : Above n u) : Above n v := by
  induction h with
  | done => exact l
  | keep _ _ _ ih =>
    rw [Above,List.forall_mem_cons] at l ⊢
    exact ⟨l.1,ih l.2⟩
  | @hole pre m a b u v p _ _ _ _ ih =>
    rw [above_append] at l ⊢
    obtain ⟨_,e⟩ := start p.left p.live m
    have y : n ≤ m := Nat.le_of_lt_succ (l.1 _ (by rw [e];exact List.mem_cons_self))
    exact ⟨fun _ k => y.trans_lt ((low_out p.right _).1 _ k),ih l.2⟩

theorem full_owner (z : 4 ∈ pre) (h : 4 < x) (o : owner (fullHead pre) x = some m) :
    owner pre x = some m := by
  obtain ⟨_,e,f,_⟩ := owner_data z h
  exact e.trans (f.symm.trans o)

def ValidZones (w : Word) := ∀ m l, (m,l) ∈ SupportY.scan w →
  ∃ s : Expr, s.val = 1 :: 2 :: unbias m l ∧ Relative s

theorem low_relative (p : Point a) (e : lowOut m a = (m+1) :: t) :
    ∃ s : Expr, s.val = 1 :: 2 :: unbias m t ∧ Relative s := by
  obtain ⟨b,rfl⟩ := p
  obtain ⟨s,k,q,h,_⟩ := Weak.write Weak.strong_ok (words_ok.read b).1
  refine ⟨s,?_,q⟩
  change unpack (Y.raw b) = s.val at h
  rw [lowOut,h] at e
  obtain ⟨l,d⟩ := k.start
  have v := congrArg (unbias m) e
  rw [unbias,List.map_map,List.map_congr_left (g:=id) (by
    intro i r;have := k.min r;dsimp;omega),List.map_id,unbias,List.map_cons] at v
  rw [d,List.tail_cons] at v
  rw [d,v,unbias];simp

theorem legal_sweep (z : 4 ∈ pre) (a : Above 4 (render g)) (h : Legal false (fullHead pre) g) :
    ∃ zs, Sweep pre (render g) zs ∧ values g = zs.map zoneValue ∧
      ∀ m l, (m,l) ∈ zs → ∃ s : Expr, s.val = 1 :: 2 :: unbias m l ∧ Relative s := by
  induction g generalizing pre with
  | nil => exact ⟨[],.done _,rfl,by simp⟩
  | cons i g ih =>
    cases h with
    | @keep _ _ x m o l r =>
      obtain ⟨zs,y,d,q⟩ := ih (List.mem_append_left [x] z) (fun _ b => a _ (.tail _ b)) r
      exact ⟨_,.skip (full_owner z (a x List.mem_cons_self) o) (ne_of_gt l) y,d,q⟩
    | @hole _ _ m ds v p o s r =>
      obtain rfl := p.plain rfl
      obtain ⟨_,⟨t,e⟩,_⟩ := p.data
      change lowOut m v = (m+1) :: t at e
      change Above 4 (lowOut m v ++ render g) at a
      rw [above_append] at a
      obtain ⟨zs,y,d,q⟩ := ih (List.mem_append_left (lowOut m v) z) a.2 r
      have b := full_owner z (a.1 (m+1) (by rw [e];simp)) o
      have l := (low_out p.point m).1
      rw [e] at l y
      obtain ⟨j,k⟩ := cut (v:=t) (fun _ f => l _ (.tail _ f)) s
      refine ⟨(m,t)::zs,?_,?_,?_⟩
      · change Sweep pre (lowOut m v ++ render g) _
        rw [e,List.cons_append]
        have sw := Sweep.weak (t:=t ++ render g) (z:=zs) b rfl (by rw [j,k];exact y)
        rw [j] at sw;exact sw
      · rw [values_hole,List.map_cons,d]
        have f := (low_out p.point m).2.1
        rw [e,lowIn,unbias,List.map_cons,show m+1-m+1=2 by omega] at f
        exact congrArg (fun v => v :: zs.map zoneValue) f.symm
      intro n l g
      rcases List.mem_cons.mp g with eq|g
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq;exact low_relative p.point e
      exact q _ _ g

structure Prepared (t : Word) : Prop where
  shape : Double t
  zones : ValidZones t
  exactNames : names t = (SupportY.scan t).map zoneValue

theorem prepared (i : R5ZYZone.Internal w) (k : Increasing Y.score Y.score (Used w f))
    (e : rename f w = some t) : Prepared t := by
  obtain ⟨ys,h,rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨g,a,b,y⟩ := actual i false
  have ff := fits i k h
  rw [a] at ff
  have legal := (b.transfer (ys:=ys) ff (u:=[1,2,4]) (fun _ _ _ _ => rfl)).1
  have l : Above 4 (render g) := by
    obtain ⟨_,v,p⟩ := i.1;rwa [←(List.cons.inj (y.symm.trans v)).2] at p
  have r : Above 4 (render (refill g ys)) := by
    have f₂ := pairs i k (fun _ _ => id) h
    rw [names,a] at f₂
    exact (walk_legal b f₂).above l
  obtain ⟨zs,h₁,h₂,h₃⟩ := legal_sweep (pre:=[4]) List.mem_cons_self r legal
  change Prepared (dropBase (render (refill (atHead false w) ys)))
  rw [a];change Prepared (4 :: render (refill g ys))
  have d : Double (4 :: render (refill g ys)) := ⟨_,rfl,r⟩
  have u := (scan_iff d).mp h₁
  refine ⟨d,by unfold ValidZones;rw [←u];exact h₃,?_⟩
  rw [names,at_four,legal.scan le_rfl,←u];exact h₂

theorem Prepared.support (i : Prepared w) : u ∈ supportLeaves w ↔ R5ZYZone.Actual w u := by
  rw [supportLeaves,i.exactNames,member_directory]
  have eq (m l) (a : (m,l) ∈ SupportY.scan w) :
      (words.read (zoneValue (m,l))).term = (logWord (1 :: 2 :: unbias m l)).term := by
    obtain ⟨s,q,r⟩ := i.zones m l a
    have h := (pack_spec (R5ZYZone.shape a q) r).2.2
    rw [q] at h;exact h
  constructor
  · rintro ⟨x,b,h⟩
    obtain ⟨⟨m,t⟩,a,rfl⟩ := List.mem_map.mp b
    rw [eq _ _ a] at h;exact ⟨_,_,a,h⟩
  rintro ⟨m,t,a,h⟩
  exact ⟨_,List.mem_map_of_mem a,by rw [eq _ _ a];exact h⟩

end R5ZRenameY
