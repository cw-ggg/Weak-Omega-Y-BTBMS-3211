import R5ZRenameYFullGrip
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZRenameYFull
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun R5ZRenameY
open R5Z.Thin (Prediction prediction)
variable {s t u v : Expr} {r d j i x y m n b e k a : ℕ} {f g : ℕ → ℕ}
variable {R : Word → Word → Prop} {w z l c pre post : Word}

/-- 两个物理区间的匹配，单独保留片首数字。 -/
inductive Step (R : Word → Word → Prop) (s t : Expr) (i j : ℕ) : ℕ → ℕ → Prop where
  | keep (hi : 2 ≤ i → ¬ Low (code s) i) : Step R s t i j (i+1) (j+1)
  | hole {x y b a : ℕ} {w z : Word} (p : Pair R w z) (u : Grip s i x b) (v : Grip t j y a)
      (left : part s i x = lowOut (num s.val b) w)
      (right : part t j y = lowOut (num t.val a) z) : Step R s t i j x y

structure Track (R : Word → Word → Prop) (s t : Expr) (n : ℕ) (f g : ℕ → ℕ) : Prop where
  size : f n = len s
  size' : g n = len t
  tail : ∀ i, n ≤ i → f (i+1) = f i+1 ∧ g (i+1) = g i+1
  digit : ∀ i, i < n → num s.val (f i) = num t.val (g i)
  steps : ∀ i, i < n → Step R s t (f i) (g i) (f (i+1)) (g (i+1))

theorem Grip.free (p : Grip s e x b) {H : Addr} (a : e < i) (w : i < x) (u : x ≤ j) :
    ¬ (code s) H i j := by
  intro bit
  exact p.exit ((code_order _).interval ((p.hold i a.le w).trans (touch bit))
    (p.peak.left.trans p.end_lt) u)

theorem Track.grids (p : Track R s t n f g) (a : f 0 = 0) (b : g 0 = 0) : Grid s n f ∧ Grid t n g := by
  have u (i) : f i < f (i+1) ∧ g i < g (i+1) := by
    rcases lt_or_ge i n with h|h
    · generalize he : f (i+1) = x;generalize he' : g (i+1) = y
      have v := p.steps i h;rw [he,he'] at v
      cases v with
      | keep => exact ⟨Nat.lt_succ_self _,Nat.lt_succ_self _⟩
      | hole _ l r => exact ⟨l.end_lt,r.end_lt⟩
    rw [(p.tail _ h).1,(p.tail _ h).2];omega
  refine ⟨⟨strictMono_nat_of_lt_succ (fun i => (u i).1),a,p.size,fun i h => (p.tail i h).1,?_⟩,
    ⟨strictMono_nat_of_lt_succ (fun i => (u i).2),b,p.size',fun i h => (p.tail i h).2,?_⟩⟩ <;>
    intro i A j h l <;> have v := p.steps i l <;>
    generalize f (i+1) = x, g (i+1) = y at v ⊢ <;> cases v with
  | keep => omega
  | hole _ s t => first | exact s.free | exact t.free

def extend (a : ℕ) (f : ℕ → ℕ) (i : ℕ) := match i with
  | 0 => a
  | i+1 => f i

theorem Track.cons (p : Track R s t n f g) (h : Step R s t i j (f 0) (g 0))
    (e : num s.val i = num t.val j) : Track R s t (n+1) (extend i f) (extend j g) := by
  refine ⟨p.size,p.size',?_,?_,?_⟩
  · rintro (_|l) k
    · omega
    exact p.tail _ (by omega : n ≤ l)
  · rintro (_|l) k
    · exact e
    exact p.digit _ (by omega : l < n)
  rintro (_|l) k
  · exact h
  exact p.steps _ (by omega : l < n)

def Path (R : Word → Word → Prop) (s t : Expr) (i j : ℕ) :=
  ∃ n f g, Track R s t n f g ∧ f 0 = i ∧ g 0 = j

theorem Path.cons (p : Path R s t x y) (h : Step R s t i j x y) (e : num s.val i = num t.val j) :
    Path R s t i j := by
  obtain ⟨n,f,g,k,rfl,rfl⟩ := p;exact ⟨_,_,_,k.cons h e,rfl,rfl⟩

theorem part_eq (h : s.val = pre ++ w ++ l) : part s pre.length (pre ++ w).length = w := by
  rw [part,h,List.take_left,List.drop_left]

theorem make_grip (h : Letter.Thin s) (o : owner pre (m+1) = some m)
    (eq : s.val = (1::pre) ++ (m+1)::w ++ l)
    (y : Above m w) (q : R5ZZoneYRun.Stop m l) :
    ∃ b, Grip s (1::pre).length ((1::pre) ++ (m+1)::w).length b ∧ num s.val b = m := by
  let i := (1::pre).length
  let x := ((1::pre) ++ (m+1)::w).length
  have ix : i < x := by simp [i,x]
  have k : x ≤ len s := by rw [len,eq];simp [x];omega
  have eq' : s.val = ([1] ++ pre) ++ (m+1)::(w ++ l) := by rw [eq,List.append_assoc];rfl
  obtain ⟨b,p,u,f,_,t⟩ := owner_at o eq' (by decide)
  change b < i at u
  have h₀ := weak_peak u (ix.trans_le k) (fun j r e => by rw [f];exact t j r e)
    ((at_append eq').trans (by rw [f])) h p
  have hold (j : ℕ) (g : i ≤ j) (v : j < x) : (code s).Touch b j := by
    apply under_digits (u.trans_le g) (v.trans_le k)
    intro n r y₀
    rw [f]
    rcases lt_or_ge n i with e|e
    · exact t _ r e
    have b₀ := y₀.trans_lt v
    rw [val_num (b₀.trans_le k)]
    have mem : s.val[n]'(b₀.trans_le k) ∈ ((1::pre) ++ (m+1)::w).drop i := by
      refine List.mem_drop_iff_getElem.mpr ⟨n-i,by change _ < x;omega,?_⟩
      simp only [Nat.add_sub_of_le e]
      exact (show ((1::pre) ++ (m+1)::w) <+: s.val from ⟨l,eq.symm⟩).getElem b₀
    rw [show ((1::pre) ++ (m+1)::w).drop i = (m+1)::w from List.drop_left] at mem
    rcases List.mem_cons.mp mem with eq₀|r
    · omega
    exact y _ r
  refine ⟨b,⟨p,h₀,ix,k,hold,?_⟩,f⟩
  intro v
  have v₀ : x < len s := v.bound.trans_eq (code_n _)
  have low : num s.val x ≤ m := by
    cases l with
    | nil => rw [len,eq,List.append_nil] at v₀;exact (lt_irrefl _ v₀).elim
    | cons a l => rw [at_append eq];exact q _ rfl
  exact (larger v).not_ge (low.trans_eq f.symm)

theorem grip_at (h : Letter.Thin s) (o : owner (1::pre) (m+1) = some m) (z : 2 ∈ pre)
    (a : Above 2 (lowOut m w)) (eq : s.val = (1::pre) ++ lowOut m w ++ l)
    (y : Point w) (n : w ≠ []) (q : R5ZZoneYRun.Stop m l) :
    ∃ b, Grip s (1::pre).length ((1::pre) ++ lowOut m w).length b ∧ num s.val b = m := by
  obtain ⟨u,e⟩ := start y n m
  have k := (low_out y m).1
  rw [e] at k eq a ⊢
  exact make_grip h (strip_one z (a _ List.mem_cons_self) o) eq (fun _ v => k _ (.tail _ v)) q

theorem path_of_walk (p : Letter.Thin s) (q : Letter.Thin t) (h : Walk R c w z)
    (cc : c = 1::pre) (a : 2 ∈ pre) (b : 2 ∈ post) (m : Agree c (1::post) w)
    (u : Above 2 w) (v : Above 2 z) (hs : s.val = c ++ w) (ht : t.val = (1::post) ++ z) :
    Path R s t c.length (1::post).length := by
  induction h generalizing pre post with
  | @done c =>
    rw [List.append_nil] at hs ht
    refine ⟨0,(· + c.length),(· + (1::post).length),⟨by simp [len,hs],by simp [len,ht],?_,?_,?_⟩,
      Nat.zero_add _,Nat.zero_add _⟩ <;> intros <;> omega
  | @keep c x y w z o l _ ih =>
    subst c
    have k := strip_one a (u _ List.mem_cons_self) o
    have next := ih (pre:=pre ++ [x]) (post:=post ++ [x]) rfl (List.mem_append_left _ a)
      (List.mem_append_left _ b) (m.keep _) (fun _ r => u _ (.tail _ r)) (fun _ r => v _ (.tail _ r))
      (by simp [hs]) (by simp [ht])
    rw [List.length_append,List.length_singleton,show 1::(post ++ [x]) = (1::post) ++ [x] from rfl,
      List.length_append,List.length_singleton] at next
    exact next.cons (.keep (fun _ => skipped (z:=[1]) k hs (by decide) l.ne'))
      ((at_append hs).trans (at_append ht).symm)
  | @hole c y A B w z pair o l₁ l₂ _ ih =>
    subst c
    obtain ⟨tail,e⟩ := start pair.left pair.live y
    have m₀ := (low_out pair.left y).1
    have m₁ := (low_out pair.right y).1
    have o' := (m (y+1) (by rw [e];rfl) (y+1) le_rfl).symm.trans o
    rw [above_append] at u v
    rw [←List.append_assoc] at hs ht
    have mm : Agree ((1::pre) ++ lowOut y A) ((1::post) ++ lowOut y B) w := by
      rw [e] at m m₀ ⊢
      exact (show Agree (1::pre) (1::post) ((y+1)::tail) from m).hole m₀ m₁ l₁
    have next := ih (pre:=pre ++ lowOut y A) (post:=post ++ lowOut y B) rfl (List.mem_append_left _ a)
      (List.mem_append_left _ b) mm u.2 v.2 hs ht
    obtain ⟨i,h,f⟩ := grip_at p o a u.1 hs pair.left pair.live l₁
    obtain ⟨j,g,k⟩ := grip_at q o' b v.1 ht pair.right pair.live' l₂
    exact next.cons (.hole pair h g (by rw [f];exact part_eq hs) (by rw [k];exact part_eq ht))
      (by rw [h.first,g.first,f,k])
end R5ZRenameYFull
