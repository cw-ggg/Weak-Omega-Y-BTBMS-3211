import R5ZSupportBTImage

/-! 逐字扩充与所有非空前段的原生性。 -/
set_option maxHeartbeats 1800000
namespace R5ZSupportBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan
open R5WReselectReview (Cut)
variable {x y a b : Cut} {F G d t : Forest} {ds ws : List Forest} {i : ℕ}

theorem emit_snoc (i : ℕ) (ws : List Forest) (t : Forest) : emit i (ws ++ [t]) =
    emit i ws ++ (shift 1 (i+(emit i ws).length-1) t).cols := by
  induction ws generalizing i with
  | nil => exact (List.append_nil _)
  | cons a ws ih =>
    rw [List.cons_append,emit_cons,emit_cons,ih,List.append_assoc,List.length_append,width_shift,
      Nat.add_assoc]

theorem join_snoc (n : ws ≠ []) (t : Forest) :
    joinLetters (ws ++ [t]) = adjoin (joinLetters ws) t := by
  cases ws with
  | nil => contradiction
  | cons d ws =>
    rw [List.cons_append,joinLetters,joinLetters,joinAt,joinAt,adjoin,Tree.cols,List.length_append,
      List.append_assoc]
    split
    · rw [emit_snoc]
    rw [← List.cons_append,emit_snoc]

theorem prior_native (n : ws ≠ []) (e : Native (joinLetters (ws ++ [t]))) :
    Native (joinLetters ws) := by
  obtain ⟨b,k⟩ := e
  rw [join_snoc n,adjoin] at k
  obtain ⟨a,u,_⟩ := prefix_cut (congrArg Tree.cols k.symm)
  exact ⟨a,by rw [u];cases joinLetters ws;rfl⟩

theorem prefix_native (n : ws ≠ []) (e : Native (joinLetters (ws ++ ds))) :
    Native (joinLetters ws) := by
  induction ds using List.reverseRecOn with
  | nil => simpa using e
  | append_singleton ds t ih =>
    rw [← List.append_assoc] at e
    exact ih (prior_native (by simp [n]) e)

theorem image_join (h : Image ws) : Native (joinLetters ws) := by
  obtain ⟨a,e,rfl⟩ := h;exact ⟨_,join_scan e.1⟩

theorem image_of_prefix (h : Image (ws ++ ds)) (n : ws ≠ []) : Image ws := by
  have v := prefix_native n (image_join h)
  cases ws with
  | nil => contradiction
  | cons d ws =>
    rw [List.cons_append,image_native] at h
    have k := (List.prefix_append (d::ws) ds).sublist
    exact image_native.mpr ⟨fun _ m => h.1 _ (k.subset m),h.2.1.sublist k,h.2.2.1,h.2.2.2.1,v⟩

theorem image_step (h : Image (ws ++ [t])) (n : ws ≠ []) :
    ∃ a b : Cut, letters a.val.val = ws ∧ Admission a b t := by
  obtain ⟨a,s,e⟩ := image_of_prefix h n
  obtain ⟨b,v,k⟩ := h
  have g := join_scan s.1;rw [e] at g
  have r := join_scan v.1;rw [k,join_snoc n,g] at r
  rw [scan_letters ((strong_raw _).mp s.1).1] at e
  exact ⟨a,b,e,s.1,v,r.symm⟩

def ValidSupports (w : List Forest) := ∀ t ∈ w, Native (support t)

def Test (w : List Forest) := ∀ u d v, w = u ++ d :: v → strictSupport d ≤ u

theorem required (h : Image ws) (u : ValidSupports ws) : Test ws := by
  intro l d v e
  subst ws
  obtain ⟨x,s,k⟩ := h
  have c := ((strong_raw _).mp s.1).1
  have g : Image (l ++ [d]) := image_of_prefix (ds:=v)
    (by rw [List.append_assoc];exact ⟨x,s,k⟩) (by simp)
  rw [scan_letters c] at k
  by_cases n : l = []
  · subst l;exact (first_strict s.1 k).le
  obtain ⟨a,b,r,w⟩ := image_step g n
  obtain ⟨y,j⟩ := u d (by simp)
  have p := supplied s.1 (d:=d) (by rw [k];simp)
  have t := support_necessary p.1 w
  rw [j] at t
  have f : Strong y.val.val := j ▸ p.strong
  rcases strict_full p j with z|z
  · rw [z];exact le_of_not_gt (List.not_lt_nil _)
  rw [z,← r];exact le_of_not_gt (fun b => t.not_gt
    ((R5TriProbe.compare _ _).mp ((letters_rank w.1 f).mp b)))
end R5ZSupportBT
