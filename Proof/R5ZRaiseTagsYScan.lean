import R5ZRaiseGridY
import R5ZTreeSY
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRaiseTagsY
open R5Z.Letter hiding Stop
open R5Z.Letter.SupportY (owner)
open R5ZZoneYRun R5ZTreeY R5ZTreeSY R5ZYZone R5ZRaisedY
variable {p r v w d : Word} {m n : ℕ} {ds : Blocks} {g : Zones}

theorem low_scan (a : Point v) (o : owner p (m+1) = some m) (s : Stop m r)
    (l : (lowOut m v).length + r.length ≤ n) : ∃ j, r.length ≤ j ∧
    values (sweep false n p (lowOut m v ++ r)) =
      (if v = [] then [] else [v]) ++ values (sweep false j (p ++ lowOut m v) r) := by
  obtain ⟨h,i,z⟩ := low_out a m
  rcases z with e|⟨t,e⟩
  · rw [e,List.length_nil,Nat.zero_add] at l
    exact ⟨n,l,by rw [if_pos ((empty_iff a m).mp e),e,List.append_nil];rfl⟩
  have b : v ≠ [] := mt (empty_iff a m).mpr (e ▸ List.cons_ne_nil _ _)
  rw [e] at l h i ⊢
  rw [List.length_cons] at l
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨k,f⟩ := cut (v:=t) (fun _ u => h _ (.tail _ u)) s
  refine ⟨n,by omega,?_⟩
  rw [List.cons_append,sweep_cons,o,if_neg b]
  simp only [limit,Bool.false_eq_true,if_false,le_refl,if_true,layer,k,f,values_hole,i,List.singleton_append]

theorem child_scan (a : Internal d) (b : 2 ≤ m) (o : owner p (m+2) = some m)
    (s : Stop (m+2) r) (l : d.length + r.length ≤ n) : ∃ j, r.length ≤ j ∧
    values (sweep false n p (d.map (· + (m-2)) ++ r)) = names d ++
      values (sweep false j (p ++ d.map (· + (m-2))) r) := by
  obtain ⟨g,z,f,rfl⟩ := actual a false
  obtain ⟨_,i,y⟩ := a.1
  have high : Above 4 (render g) := (List.cons.inj i).2.symm ▸ y
  rw [List.length_cons] at l
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have e : 4 + (m-2) = m+2 := by omega
  rw [←e] at o s
  have k := segment f high (shadow p le_rfl (m-2)) s (n:=n) (by omega)
  rw [names,z,List.map_cons,List.cons_append,sweep_cons,o]
  simp only [List.append_assoc,List.singleton_append] at k
  simp only [limit,Bool.false_eq_true,if_false,if_neg (by omega : ¬4+(m-2) ≤ m+1),values_keep]
  exact k

theorem packet_scan (a : LettersOK ds) (c : Point v) (b : 2 ≤ m)
    (o : owner p (leading m ds) = some m) (s : Stop m r)
    (l : (emit (.hole m ds v)).length + r.length ≤ n) : ∃ j, r.length ≤ j ∧
    values (sweep false n p (emit (.hole m ds v) ++ r)) = packetNames ds v ++
      values (sweep false j (p ++ emit (.hole m ds v)) r) := by
  induction ds generalizing n p with
  | nil => exact low_scan c o s l
  | cons d ds ih =>
    have i := a _ List.mem_cons_self
    have u : LettersOK ds := fun _ y => a _ (.tail _ y)
    have h : Pieces ds := fun _ y => (u _ y).1
    change owner p (m+2) = some m at o
    have eq : emit (.hole m (d::ds) v) = d.map (· + (m-2)) ++ emit (.hole m ds v) := by
      rw [emit,emit,kidsOut,kidsOut,List.flatten_cons,List.map_append,List.append_assoc]
      rw [List.map_congr_left (l:=d) (f:=fun i => i+m-2) (g:=(· + (m-2))) (by intro x _;omega)]
    have t : Stop (m+2) (emit (.hole m ds v) ++ r) := by
      apply stop_append _ (fun _ y => (s _ y).trans (by omega))
      rcases (kids_out h m).2.2 with rfl|⟨_,e⟩
      · change Stop (m+2) (lowOut m v)
        rcases (low_out c m).2.2 with e|⟨_,e⟩ <;> simp [Stop,e]
      simp [Stop,emit,e]
    have f : (d.map (· + (m-2))).reverse.find? (· < m+2) = none := by
      apply List.find?_eq_none.mpr
      intro x y;obtain ⟨j,k,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp y)
      obtain ⟨_,rfl,z⟩ := i.1
      have : 4 ≤ j := (List.mem_cons.mp k).elim (fun e => e.ge) (fun e => (z _ e).le)
      simp;omega
    have o' : owner (p ++ d.map (· + (m-2))) (m+2) = some m := by
      rw [owner,List.reverse_append,List.find?_append,f];exact o
    rw [eq,List.length_append,List.length_map] at l
    obtain ⟨j,g,k⟩ := child_scan i b o t (n:=n) (by rw [List.length_append];omega)
    rw [List.length_append] at g
    obtain ⟨j',g',k'⟩ := ih u (owner_lower o' (R5ZRaiseGridY.lead_range _ _).1
      (R5ZRaiseGridY.lead_range _ _).2) g
    refine ⟨j',g',?_⟩
    rw [eq,List.append_assoc,k,k',←List.append_assoc p]
    simp only [packetNames,List.flatMap_cons,List.append_assoc]

theorem scan_packets (a : Legal true p g) (l : (render g).length ≤ n)
    (b : Above 6 (render g)) (u : ∀ i ∈ p, i ≤ 4 ∨ 7 ≤ i)
    (ok : ∀ q ∈ packets g, LettersOK q.1) :
    values (sweep false n p (render g)) = (packets g).flatMap fun q => packetNames q.1 q.2 := by
  induction a generalizing n with
  | nil => cases n <;> rfl
  | @keep p g x m o k _ ih =>
    rw [render_keep,List.length_cons] at l
    change m+2 < x at k
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have z := ih (n:=n) (by omega) (fun _ y => b _ (.tail _ y)) (by
      intro i y;rcases List.mem_append.mp y with y|y
      · exact u _ y
      obtain rfl := List.mem_singleton.mp y;exact .inr (b _ List.mem_cons_self)) ok
    rw [render_keep,sweep_cons,o]
    simp only [limit,Bool.false_eq_true,if_false,if_neg (by omega : ¬ x ≤ m+1),values_keep]
    exact z
  | @hole p g m ds v a o s _ ih =>
    rw [render_hole,above_append] at b
    have t := u _ (List.mem_reverse.mp (List.mem_of_find?_eq_some o))
    have y := b.1 _ (show leading m ds ∈ _ by obtain ⟨_,e⟩ := a.data.2.1;rw [e];simp)
    have z := (R5ZRaiseGridY.lead_range m ds).2
    rw [render_hole,List.length_append] at l
    obtain ⟨j,h,k⟩ := packet_scan (ds:=ds) (ok (ds,v) List.mem_cons_self) a.point (by omega) o s l
    rw [render_hole,k,ih h b.2 (fun i t => (List.mem_append.mp t).elim (u i) (fun y => .inr (b.1 i y)))
      (fun q t => ok q (.tail _ t))]
    rfl

theorem original_names (a : RealHead w) :
    names w = (packets (atHead true w)).flatMap fun q => packetNames q.1 q.2 := by
  obtain ⟨g,e,k,l⟩ := actual a.1 true
  obtain ⟨_,i,h⟩ := a.2
  have b : Above 6 (render g) := (List.cons.inj (i.symm.trans l)).2 ▸ h
  have ok : ∀ q ∈ packets g, LettersOK q.1 := by
    rintro ⟨ds,v⟩ y d m
    exact R5ZYFirst.native_iff.mp ((real_packet a.1 (ds:=ds) (v:=v) (by rw [e];exact y)).2.2.2.2.2 d m).1
  rw [e,names,l,at_four]
  exact scan_packets k le_rfl b (by simp) ok
end R5ZRaiseTagsY
