import R5ZBTAdmitLeast
set_option maxHeartbeats 1600000
namespace R5ZBTAdmit
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZPaste
open R5WReselectReview (Cut)
variable {A B d E : Forest} {a c o : ColAddr} {x y : Cut} {i j k n p q : ℕ} {u : Column}

variable {w : List Forest} {a : Cut}

/-- `template_rebase.md` (2)–(3)，以真实最小许可表示 σ。 -/
def MinTest (w : List Forest) := ∀ u d v, w = u ++ d :: v →
  ∀ a, Least d a → above d (letters a.val.val) ≤ u

theorem min_required (h : Image w) : MinTest w := by
  intro u d v e a k
  subst w
  have q : Image (u ++ [d]) := image_of_prefix (ds:=v) (by rw [List.append_assoc];exact h) (by simp)
  obtain ⟨x,s,f⟩ := h
  rw [scan_letters ((strong_raw _).mp s.1).1] at f
  have p := supplied s.1 (d:=d) (by rw [f];simp)
  by_cases n : u = []
  · subst u
    obtain ⟨_,_,_,t,b,j⟩ := image_native.mp q
    have r := (eq_minimum p k).mp (join_prefix j)
    rw [strictSupport,r] at t;exact t.le
  obtain ⟨b,c,r⟩ := q
  have l := letters_order ((strong_raw _).mp c.1).1
  rw [scan_letters ((strong_raw _).mp c.1).1] at r
  rw [r] at l
  have q' : Image (u ++ [d]) := ⟨b,c,by rw [scan_letters ((strong_raw _).mp c.1).1,r]⟩
  exact (min_before p k (image_of_prefix q' n) n l).mpr (thresholds q' u d [] rfl n)

/-- 真实最小起点版本的非空词像定理。无材料、支撑或弱区原生性假设。 -/
theorem min_image (n : w ≠ []) :
    Image w ↔ Desc w ∧ (∀ d ∈ w, Supplied d) ∧ MinTest w := by
  constructor
  · intro h
    refine ⟨?_,?_,min_required h⟩
    · obtain ⟨x,s,rfl⟩ := h
      rw [scan_letters ((strong_raw _).mp s.1).1];exact letters_order ((strong_raw _).mp s.1).1
    obtain ⟨x,s,rfl⟩ := h
    rw [scan_letters ((strong_raw _).mp s.1).1];exact fun _ m => supplied s.1 m
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w d ih =>
    rintro ⟨l,t,r⟩
    have p := t d (by simp)
    obtain ⟨a,h,_⟩ := minimum p
    have g := r w d [] rfl a h
    by_cases z : w = []
    · subst w
      obtain ⟨e,k⟩ := min_empty p h (g.antisymm (le_of_not_gt (List.not_lt_nil _)))
      exact start_image p ⟨a,e⟩ (pasting p) k
    have q : Image w := ih z ⟨(List.pairwise_append.mp l).1,fun _ m => t _ (List.mem_append_left _ m),
      fun u b v e => r u b (v ++ [d]) (by rw [e,List.append_assoc,List.cons_append])⟩
    exact extend q z p l ((min_before p h q z l).mp g)

theorem min_single (p : Supplied d) (h : Least d a) :
    Image [d] ↔ above d (letters a.val.val) = [] := by
  refine ⟨fun g => (min_required g [] d [] rfl a h).antisymm (le_of_not_gt (List.not_lt_nil _)),?_⟩
  intro z;obtain ⟨e,k⟩ := min_empty p h z;exact start_image p ⟨a,e⟩ (pasting p) k

/-- 所需的严格前段自身就能作为 d 以前的词，且它逐词序最小。 -/
theorem min_word (p : Supplied d) (h : Least d a) :
    let K := above d (letters a.val.val)
    Image (K ++ [d]) ∧ ∀ u, Image (u ++ [d]) → K ≤ u := by
  refine ⟨?_,fun u g => min_required g u d [] rfl a h⟩
  by_cases z : above d (letters a.val.val) = []
  · rw [z];exact (min_single p h).mpr z
  have k := (min_full p h).resolve_left z
  rw [k] at z ⊢
  obtain ⟨b,t⟩ := h.1
  have g : Image (letters a.val.val) := by
    refine ⟨a,⟨t.1,fun e => z (by rw [e];rfl)⟩,scan_letters ((strong_raw _).mp t.1).1⟩
  have l : Desc (letters a.val.val ++ [d]) := by
    rw [Desc,List.pairwise_append]
    refine ⟨letters_order ((strong_raw _).mp t.1).1,by simp,?_⟩
    intro r m q v
    obtain rfl := List.mem_singleton.mp v
    rw [← k] at m
    unfold above at m
    clear g k z
    generalize letters a.val.val = w at m
    induction w with
    | nil => contradiction
    | cons b w ih =>
      rw [List.takeWhile_cons] at m;split at m
      · next y =>
          rcases List.mem_cons.mp m with rfl|m
          · exact (of_decide_eq_true y).le
          exact ih m
      contradiction
  apply extend g z p l
  rw [join_letters t.1];exact support_necessary p.1 t
end R5ZBTAdmit
