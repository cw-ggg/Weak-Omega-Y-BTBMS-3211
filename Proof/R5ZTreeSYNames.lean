import R5ZTreeSYScan
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5ZTreeSY
open R5Z.Letter hiding Stop
open R5Z.Letter.SupportY R5ZZoneYRun R5ZTreeY R5ZYZone
variable {n : ℕ} {p r u v w d h : Word} {ds : Blocks}

def Ready (p : Word) := owner p 5 = some 4 ∧ owner p 6 = some 4

theorem Ready.append (a : Ready p) (b : Above 5 u) : Ready (p ++ u) := by
  have f : u.reverse.find? (· < 6) = none := by
    apply List.find?_eq_none.mpr
    intro i m;have := b i (List.mem_reverse.mp m);simp;omega
  unfold Ready
  rw [bypass b le_rfl]
  refine ⟨a.1,?_⟩
  rw [owner,List.reverse_append,List.find?_append,f]
  exact a.2

theorem child_names (a : Internal d) (e : Ready p) (s : Stop 6 r)
    (l : d.length + r.length ≤ n) : ∃ j, r.length ≤ j ∧
    values (sweep false n p (d.map (· + 2) ++ r)) = names d ++
      values (sweep false j (p ++ d.map (· + 2)) r) := by
  obtain ⟨g,z,f,rfl⟩ := actual a false
  obtain ⟨_,i,b⟩ := a.1
  have high : Above 4 (render g) := (List.cons.inj i).2.symm ▸ b
  rw [List.length_cons] at l
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have k := segment f high (shadow p le_rfl 2) s (n:=n) (by omega)
  rw [names,z,List.map_cons,List.cons_append,sweep_cons,show owner p (4+2) = some 4 from e.2]
  simp only [List.append_assoc,List.singleton_append] at k
  exact k

theorem low_names (a : Point v) (e : Ready p) (l : (lowOut 4 v).length ≤ n) :
    values (sweep false n p (lowOut 4 v)) = if v = [] then [] else [v] := by
  obtain ⟨b,c,k⟩ := low_out a 4
  rcases k with z|⟨t,z⟩
  · rw [if_pos ((empty_iff a 4).mp z),z];cases n <;> rfl
  have h : v ≠ [] := mt (empty_iff a 4).mpr (z ▸ List.cons_ne_nil _ _)
  rw [z] at l b c ⊢
  rw [List.length_cons] at l
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨f,g⟩ := cut (m:=4) (v:=t) (fun _ j => b _ (.tail _ j)) (w:=[]) (by simp [Stop])
  rw [List.append_nil] at f g
  rw [sweep_cons,show owner p (4+1) = some 4 from e.1,if_neg h]
  simp only [limit,Bool.false_eq_true,if_false,le_refl,if_true,layer,f,g,values_hole,c]
  cases n <;> rfl

theorem raw_names (a : LettersOK ds) (b : Point v) (e : Ready p) (l : (raw ds v).length ≤ n) :
    values (sweep false n p (raw ds v)) = ds.flatMap names ++ if v = [] then [] else [v] := by
  induction ds generalizing p n with
  | nil => exact low_names b e l
  | cons d ds ih =>
    have i := a _ List.mem_cons_self
    have u : LettersOK ds := fun _ m => a _ (.tail _ m)
    have h : Pieces ds := fun _ m => (u _ m).1
    have f : Above 5 (d.map (· + 2)) := by
      obtain ⟨_,rfl,y⟩ := i.1
      intro x m;obtain ⟨j,k,rfl⟩ := List.mem_map.mp m
      rcases List.mem_cons.mp k with rfl|k
      · decide
      have := y _ k;omega
    rw [raw_cons,List.length_append,List.length_map] at l
    obtain ⟨j,g,k⟩ := child_names i e (raw_ok h b).2.1 l
    rw [raw_cons,k,ih u (e.append f) g,List.flatMap_cons,List.append_assoc]

theorem names_join (a : RealHead h) (b : LettersOK ds) (c : Point v) :
    names (h ++ raw ds v) = names h ++ ds.flatMap names ++ if v = [] then [] else [v] := by
  obtain ⟨g,z,f,rfl⟩ := actual a.1 false
  obtain ⟨_,i,y⟩ := a.2
  have high : Above 6 (render g) := (List.cons.inj i).2.symm ▸ y
  have e : Ready ([1,2,4] ++ render g) := Ready.append ⟨rfl,rfl⟩
    (fun _ m => lt_trans (by decide : 5 < 6) (high _ m))
  have s := (raw_ok (ds:=ds) (fun _ m => (b _ m).1) c).2.1
  obtain ⟨j,l,k⟩ := segment f high (shadow [1,2] (by decide : 4 ≤ 6) 0) s le_rfl
  simp only [Nat.add_zero,show (render g).map (fun i => i) = render g from List.map_id _,List.cons_append,List.nil_append] at k
  rw [names,names,z,List.cons_append,at_four,List.append_assoc,List.length_append]
  exact k.trans (congrArg (values g ++ ·) (raw_names b c e l))
end R5ZTreeSY
