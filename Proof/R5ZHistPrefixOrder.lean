import R5ZHistPrefixTrace
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}
variable {t : Patch}

theorem pullClear (z : A.length = p+1+d) (h : Sound A) (fit : Formed (forest R))
    (l : x ≤ p) (old : Clear (p+1) (p+1+1+d) R) (fin : Finish A (project x (forest R)) (forest U)) :
    Clear p (p+1+d) U := by
  obtain ⟨J,t0⟩ := intervalImage old (by omega)
  rw [Nat.add_sub_cancel_left] at t0
  let B := A.take (p+1)
  let T := A.drop (p+1)
  have eq : A = B ++ T := (List.take_append_drop _ _).symm
  have size : B.length = p+1 := by simp [B,z]
  have r : T.length = d := by simp [T,z]
  have gap := gap_insert (sound_prefix h (List.take_prefix (p+1) A)) (by change 0 < B.length;omega) T
  change Gap B.length T.length B (B ++ T) at gap
  rw [size,r,← eq] at gap
  rw [← t0] at fit fin
  rw [project_square (by omega) (formed_back fit)] at fin
  rcases fin with e|cl
  · exact clearOfImage e.symm
  obtain ⟨K,k,_⟩ := projection_unique B x (formed_back fit)
  exact clearOfImage (close_same (gap_close gap k) cl)

theorem newOrder (h : Host A b) (o : Current A b t.before) (ord : Orderly (A.length+1) t.before)
    (w : Write A b t) (fit : Fit (A.length+1) t.new) : Orderly (A.length+1) t.new := by
  intro P c T e p f
  have y := high_result w.key.1 (w.read.formed o.fit.1) (w.read_band o.fit.2) w.close fit.2
  have ge := first_ge (test_below (y _ _ _ e)) f
  by_cases lt : p+1 < A.length+1+P.length
  · have fr := high_below w.read.selection.run
    rw [PhysBT.shift_cols,List.forall_mem_map] at fr
    have v := w.read.formed o.fit.1
    obtain ⟨a,R,u,k,m⟩ := deeperOrigin (by simp) v (fun a r => by
      rw [← below_move le_rfl t.kept.length];exact fr a r) w.close e f ge lt
    have clear := ord.read w.read _ _ _ u _ k
    have form : Formed (forest (a::R)) := by
      apply Protect.shorter_formed v;rw [u];exact fun _ r => List.mem_append.mpr (.inr r)
    have snd := column_sound h.sound (by simpa using fit.2 : Rows (A ++ [b]).length t.new)
      (B := P) (c := c) (F := PhysBT.body ((A ++ [b]).length+P.length) T) (by
        rw [← unpack t.new,e];exact here _ _ _ _)
    let d := A.length+1+P.length-(p+1)
    rw [List.length_map,show A.length+1+1+P.length=p+1+1+d by unfold d;omega] at clear
    rw [show A.length+1+P.length=p+1+d by unfold d;omega]
    exact pullClear (by simp;unfold d;omega) (sound_prefix snd (List.prefix_append _ _)) form ge clear m
  intro B a F r q H g;omega
end R5Z.HistPrefix
