import R5ZBTAdmitCross
set_option maxHeartbeats 1600000
namespace R5ZBTAdmit
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZPaste
open R5WReselectReview (Cut)
variable {A B d E : Forest} {a c o : ColAddr} {x y : Cut} {i j k n p q : ℕ} {u : Column}

open R5ZBTZone
variable {ws : List Forest}

def Supported (d : Forest) := Native (support d) ∨
    (strictSupport d = [] ∧ support d ≤ primary d)

theorem necessary (h : Image ws) (v : ∀ b ∈ ws, Supported b) : Test ws := by
  intro u b t e
  have m : b ∈ ws := by rw [e];simp
  rcases v _ m with ⟨a,k⟩|⟨k,_⟩
  case inr => rw [k];exact le_of_not_gt (List.not_lt_nil _)
  have g : Image (u ++ [b]) := image_of_prefix (ds:=t) (by rw [List.append_assoc];exact e ▸ h) (by simp)
  by_cases n : u = []
  · rw [n] at g ⊢;exact (image_native.mp g).2.2.2.1.le
  obtain ⟨x,y,r,w⟩ := image_step g n
  obtain ⟨z,s,f⟩ := h
  rw [scan_letters ((strong_raw _).mp s.1).1] at f
  have p := supplied s.1 (d:=b) (by rw [f];exact m)
  have l := support_necessary p.1 w
  rw [k] at l
  have q : Strong a.val.val := k ▸ p.strong
  rcases strict_full p k with j|j
  · rw [j];exact le_of_not_gt (List.not_lt_nil _)
  rw [j,← r];exact le_of_not_gt (fun b => l.not_gt ((R5TriProbe.compare _ _).mp ((letters_rank w.1 q).mp b)))

theorem sufficient (v : ∀ b ∈ ws, Supported b) (h : Desc ws)
    (p : ∀ b ∈ ws, Supplied b) (t : Test ws)
    (z : ∃ b u, ws = b :: u ∧ Native (support b)) : Image ws := by
  induction ws using List.reverseRecOn with
  | nil => obtain ⟨_,_,f,_⟩ := z;contradiction
  | append_singleton ws d ih =>
    have s := p d (by simp)
    have g := t ws d [] rfl
    by_cases n : ws = []
    · subst ws;obtain ⟨b,u,e,w⟩ := z
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact start_image s w (pasting s) (g.antisymm (le_of_not_gt (List.not_lt_nil _)))
    have l := List.pairwise_append.mp h
    have f : Image ws := by
      refine ih (fun _ m => v _ (List.mem_append_left _ m)) l.1
        (fun _ m => p _ (List.mem_append_left _ m)) (fun a b c e => ?_) ?_
      · exact t a b (c ++ [d]) (by rw [e,List.append_assoc,List.cons_append])
      obtain ⟨b,u,e,w⟩ := z
      obtain ⟨a,r,rfl⟩ := List.exists_cons_of_ne_nil n
      obtain rfl := (List.cons.inj e).1;exact ⟨_,_,rfl,w⟩
    rcases v d (by simp) with w|⟨_,w⟩
    · exact nonempty_extend f n s w (pasting s) g h
    apply extend f n s h
    obtain ⟨x,c,e⟩ := f
    have k := join_scan c.1;rw [e] at k
    rw [scan_letters ((strong_raw _).mp c.1).1] at e
    obtain ⟨a,r,rfl⟩ := List.exists_cons_of_ne_nil n
    exact w.trans ((primary_first s.1 c.1 e (l.2.2 _ (.head _) _ (.head _))).trans_eq k.symm)

theorem supported_image (v : ∀ b ∈ d :: ws, Supported b) : Image (d :: ws) ↔
    Desc (d :: ws) ∧ (∀ b ∈ d :: ws, Supplied b) ∧ Native (support d) ∧ Test (d :: ws) := by
  constructor
  · intro h;obtain ⟨l,p,n,_⟩ := read_iff.mp h;exact ⟨l,p,n,necessary h v⟩
  rintro ⟨l,p,n,t⟩;exact sufficient v l p t ⟨_,_,rfl,n⟩

/-- 所有非首字母均无需另验支撑或最大材料的原生性。 -/
theorem leaf_image (v : ∀ b ∈ d :: ws, ZoneData b) : Image (d :: ws) ↔
    Desc (d :: ws) ∧ Native (support d) ∧ LeafTest Occurs (d :: ws) := by
  rw [supported_image (fun b m => (v b m).split),and_iff_right (show ∀ b ∈ d :: ws, Supplied b from
    fun b m => (v b m).1)]
  apply and_congr_right;intro h
  apply and_congr_right;intro _
  apply leaf_test h
  intro b m;obtain ⟨p,s,u,r⟩ := v b m;exact leaf_formula p s u r

theorem checked_leaf (v : ∀ b ∈ d :: ws, ZoneData b) : Image (d :: ws) ↔
    Desc (d :: ws) ∧ check (support d) = true ∧ LeafTest Occurs (d :: ws) := by
  rw [check_iff,leaf_image v]
end R5ZBTAdmit
