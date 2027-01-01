import R5ZSupportBTFuel

/-! 实际支撑与许可的接合。把剩余原生性义务精确分开。 -/
set_option maxHeartbeats 1600000
namespace R5ZSupportBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan
open R5WReselectReview (Cut)
variable {x y a b : Cut} {F G d t : Forest} {ds ws : List Forest}

theorem native_support (s : Supplied d) (v : Native (best d)) : Native (support d) := by
  rcases s.2 with ⟨x,y,h⟩|⟨x,k,u,rfl⟩
  · obtain ⟨a,k⟩ := v
    obtain ⟨cs,r⟩ := (support_min s.1 h).1
    rw [k] at r
    obtain ⟨b,e,_⟩ := prefix_cut r.symm
    exact ⟨_,by rw [e];cases support d;rfl⟩
  exact ⟨x,cap_support k u⟩

theorem least_install (s : Supplied d) (v : Native (support d)) (j : Pasting d) :
    ∃! a : Cut, support d = a.val.val ∧ Least d a := by
  obtain ⟨a,k⟩ := v
  have f : Strong a.val.val := k ▸ s.strong
  have b : ∀ t ∈ doubles a.val.val, d ≤ t := fun _ m => (strict_piece s k m).le
  obtain ⟨x,e⟩ := j a f b (supplied_below s k f b le_rfl)
  have p := s.1
  have y : Strong x.val.val ∧ high x.val.val = high a.val.val ∧ doubles x.val.val = doubles a.val.val ++ [d] := by
    obtain ⟨u,r,g,_,n⟩ := high_spec f
    have w := rebuild f
    rw [r] at w
    have len := congrArg (fun z : Forest => z.cols.length) w
    rw [Tree.cols,List.length_append] at len
    have z : Word (doubles a.val.val ++ [d]) := by
      intro b m
      rcases List.mem_append.mp m with t|t
      · exact doubles_block ((strong_raw _).mp f).1 t
      obtain rfl := List.mem_singleton.mp t;exact p
    have q := encode_append (x:=x) g n z (by
      rw [← e,adjoin,Tree.cols,emit_snoc,len,← List.append_assoc]
      exact congrArg (· ++ _) (congrArg Tree.cols w).symm)
    rw [r];exact q
  have nz : x.val.val ≠ rootBT := by
    intro t;have b := y.2.2;rw [t] at b
    change [] = _ at b;simp at b
  exact ⟨a,⟨k,least_of_install p k (b:=x) ⟨f,⟨y.1,nz⟩,e.symm⟩⟩,fun _ h =>
    raw_injective (h.1.symm.trans k)⟩

theorem cap_reinsert (s : Strong x.val.val) (u : doubleRoot ∉ x.val.val.cols)
    (j : Pasting (lift x.val.val)) : Least (lift x.val.val) x := by
  have p : Supplied (lift x.val.val) := ⟨lift_block ((strong_raw _).mp s).1,.inr ⟨x,s,u,rfl⟩⟩
  obtain ⟨y,⟨e,t⟩,_⟩ := least_install p ⟨x,cap_support s u⟩ j
  rw [cap_support s u] at e;obtain rfl := raw_injective e;exact t

theorem image_iff (n : ws ≠ []) (v : ∀ d ∈ ws, Native (best d))
    (j : ∀ d ∈ ws, Pasting d) : Image ws ↔ Desc ws ∧ (∀ d ∈ ws, Supplied d) ∧ Test ws := by
  by_cases h : ∀ d ∈ ws, Supplied d
  · exact strict_image n (fun d m => native_support (h d m) (v d m)) j
  refine iff_of_false ?_ (fun t => h t.2.1)
  rintro ⟨a,s,rfl⟩;apply h;rw [scan_letters ((strong_raw _).mp s.1).1]
  exact fun _ m => supplied s.1 m

/-- 可直接查输入的块形、次序、实际起点与回装落点；不要求提供许可见证。 -/
theorem image_checked : Image (d::ds) ↔ Word (d::ds) ∧ Desc (d::ds) ∧
    Strong (support d) ∧ doubleRoot ∉ (support d).cols ∧ lift (support d) ≤ d ∧
    Native (joinLetters (d::ds)) := by
  constructor
  · intro g
    obtain ⟨p,q,r,t,w⟩ := image_native.mp g
    obtain ⟨x,e⟩ := w
    obtain ⟨a,k⟩ := join_prefix e
    have h := (strict_nil r k).mp t
    refine ⟨p,q,r.strong,?_,?_,x,e⟩
    · rw [k];exact h.2.1
    rw [k];exact h.2.2
  rintro ⟨p,q,s,n,u,x,e⟩
  obtain ⟨a,k⟩ := join_prefix e
  rw [joinLetters,k] at e
  rw [k] at s n u
  obtain ⟨g,w⟩ := join_encode p q ⟨s,n,u⟩ e
  refine ⟨x,⟨g,?_⟩,by rw [scan_letters ((strong_raw _).mp g).1,w]⟩
  intro t;rw [t] at w;contradiction

theorem all_supports (s : Strong x.val.val) (m : d ∈ scanLetters x.val.val) :
    Strong (support d) ∧ mu (support d) ≤ mu d ∧ support d ≤ x.val.val ∧
    (d ∈ doubles x.val.val → support d < x.val.val) := by
  rw [scan_letters ((strong_raw _).mp s).1] at m
  have p := supplied s m
  have k : d ∈ doubles x.val.val → support d < x.val.val := by
    intro v;obtain ⟨a,b,h,t,r⟩ := permits s v
    exact (support_necessary p.1 h).trans_lt ((R5TriProbe.compare _ _).mp (t.trans_le r))
  refine ⟨p.strong,p.small,?_,k⟩
  rw [letters] at m;split at m
  · rcases prepend_mem m with rfl|v
    · obtain ⟨a,e,h,l,n⟩ := high_spec s
      rw [e,cap_support h n];exact le_of_not_gt (fun b => l.not_gt ((R5TriProbe.compare _ _).mpr b))
    exact (k v).le
  exact (k m).le
end R5ZSupportBT
