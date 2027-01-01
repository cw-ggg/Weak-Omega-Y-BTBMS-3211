import R5ZSupportBTStrict

/-! 以原生落点作额外检验的精确像，以及对后续字母的逐段严格支撑条件。 -/
set_option maxHeartbeats 1800000
namespace R5ZSupportBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan
open R5WReselectReview (Cut)
variable {x y a b : Cut} {F G d t : Forest} {ds ws : List Forest} {i : ℕ}

theorem sites_emit (p : Word ws) (l : 0 < i) (e : F.cols.drop i = emit i ws) :
    (sites i (F.cols.drop i)).map (scanAt F) = ws := by
  induction ws generalizing i with
  | nil => rw [e];rfl
  | cons d ws ih =>
    have r := p.cons.1.shifted (i-1)
    obtain ⟨cs,k⟩ := r.start
    have z := r.2;rw [k,List.tail_cons] at z
    have num := width_shift d (i-1);rw [k,List.length_cons] at num
    have first : scanAt F i = d := by
      rw [scanAt,tailAt,e,trim_emit p,mapped_shift l]
    have y : F.cols.drop (i+d.cols.length) = emit (i+d.cols.length) ws := by
      rw [← List.drop_drop,e,emit_cons,← width_shift d (i-1)]
      rw [List.drop_left,width_shift]
    have u (j) : sites j cs = [] := by
      clear k num
      induction cs generalizing j with
      | nil => rfl
      | cons c cs ih =>
        rw [sites_cons,if_pos (z c (.head _))];exact ih (fun _ m => z _ (.tail _ m)) _
    rw [e,emit_cons,k,List.cons_append,sites_cons,if_neg (by decide),sites_append,u,List.nil_append,
      show i+1+cs.length = i+d.cols.length by omega,List.map_cons,first,← y]
    exact congrArg (d :: ·) (ih p.cons.2 (by omega) y)


theorem emit_clean (p : Word ws) {c : Column} (m : c ∈ emit i ws) : c ≠ [] ∧ c ≠ lowRoot := by
  induction ws generalizing i with
  | nil => contradiction
  | cons d ws ih =>
    rw [emit_cons] at m
    rcases List.mem_append.mp m with t|t
    · have r := p.cons.1.shifted (i-1)
      obtain ⟨cs,k⟩ := r.start
      have z := r.2;rw [k,List.tail_cons] at z
      rw [k] at t
      rcases List.mem_cons.mp t with rfl|t
      · decide
      have v := z _ t
      exact ⟨fun y => by rw [y] at v;contradiction,fun y => by rw [y] at v;contradiction⟩
    exact ih p.cons.2 t

theorem encode_append (s : Strong a.val.val) (u : doubleRoot ∉ a.val.val.cols) (p : Word ws)
    (e : x.val.val.cols = a.val.val.cols ++ emit a.val.val.cols.length ws) :
    Strong x.val.val ∧ high x.val.val = a.val.val ∧ doubles x.val.val = ws := by
  obtain ⟨cs,k,n⟩ := clean_cols ((strong_raw _).mp s).1
  have z : Strong x.val.val := by
    refine ⟨⟨by rw [R4Validity.columns,e,k];rfl,?_⟩,?_⟩
    · rw [R4Validity.columns,← List.map_tail,e,List.tail_append_of_ne_nil (by rw [k];simp)]
      intro m
      obtain ⟨c,h,f⟩ := List.mem_map.mp m
      obtain rfl := (R4Validity.col_nil _).mp f
      rcases List.mem_append.mp h with h|h
      · rw [k,List.tail_cons] at h;exact n h
      exact (emit_clean p h).1 rfl
    rw [e];intro m
    exact (List.mem_append.mp m).elim s.2 (fun t => (emit_clean p t).2 rfl)
  have l := width_pos (R5Global.Ordinary.positive ((strong_raw _).mp s).1)
  have j : cut x.val.val = a.val.val.cols.length := by
    rw [cut,e,List.idxOf_append_of_notMem u]
    cases ws with
    | nil => exact Nat.add_zero _
    | cons d ds => obtain ⟨_,k⟩ := emit_start p.cons.1 _ ds;rw [k,List.idxOf_cons_self,Nat.add_zero]
  refine ⟨z,?_,?_⟩
  · rw [high,j,e,List.take_left];cases a.val.val;rfl
  have y : x.val.val.cols.drop a.val.val.cols.length = emit a.val.val.cols.length ws := by
    rw [e,List.drop_left]
  rw [cut_doubles z,j]
  refine Eq.trans ?_ (sites_emit p l y)
  apply List.map_congr_left
  intro i m
  have d : [] ∉ emit a.val.val.cols.length ws := fun b => (emit_clean p b).1 rfl
  rw [y] at m
  exact (scan_site ((sites_mem y d).mp m).2).symm

theorem join_encode (p : Word (d :: ds)) (ord : (d :: ds).Pairwise (fun b c => c ≤ b)) (f : Fits a d)
    (e : joinAt a.val.val d ds = x.val.val) :
    Strong x.val.val ∧ letters x.val.val = d :: ds := by
  have eq := congrArg Tree.cols e.symm
  rw [joinAt,Tree.cols] at eq
  split at eq
  · next h =>
    obtain ⟨s,k,u⟩ := encode_append f.1 f.2.1 p.cons.2 eq
    have q := (high_trivial s).mp (by rw [k];exact h.1)
    refine ⟨s,?_⟩
    rw [letters,if_pos q,k,u,h.2]
    cases ds with
    | nil => rfl
    | cons t ts =>
      rw [prepend,if_pos ((List.pairwise_cons.mp ord).1 _ (.head _))]
  next h =>
    obtain ⟨s,k,u⟩ := encode_append f.1 f.2.1 p eq
    refine ⟨s,?_⟩
    rw [letters,k,u];split
    · next l =>
      have v := (high_trivial s).mpr l
      rw [k] at v
      rw [prepend,if_neg (f.2.2.lt_of_ne (fun y => h ⟨v,y⟩)).not_ge]
    rfl

theorem join_prefix (e : joinLetters (d::ds) = x.val.val) : ∃ a : Cut, support d = a.val.val := by
  have t := congrArg Tree.cols e.symm
  rw [joinLetters,joinAt,Tree.cols] at t
  obtain ⟨a,k,_⟩ := prefix_cut t
  exact ⟨_,by rw [k];cases support d;rfl⟩

def Desc (w : List Forest) := w.Pairwise (fun b c => c ≤ b)

def Native (F : Forest) := ∃ a : Cut, F = a.val.val

def Image (w : List Forest) := ∃ a : Cut, leaf a.val.val ∧ scanLetters a.val.val = w

theorem image_native : Image (d::ds) ↔ Word (d::ds) ∧ Desc (d::ds) ∧ Supplied d ∧
    strictSupport d = [] ∧ Native (joinLetters (d::ds)) := by
  constructor
  · rintro ⟨a,h,v⟩
    have c := ((strong_raw _).mp h.1).1
    rw [scan_letters c] at v
    refine ⟨?_,?_,supplied h.1 (by rw [v];exact .head _),first_strict h.1 v,⟨a,?_⟩⟩
    · rw [← v];exact fun _ m => letters_block h.1 m
    · rw [← v];exact letters_order c
    rw [← v,join_letters h.1]
  rintro ⟨p,q,r,t,x,v⟩
  obtain ⟨a,e⟩ := join_prefix v
  have f := (strict_nil r e).mp t
  rw [joinLetters,e] at v
  obtain ⟨s,k⟩ := join_encode p q f v
  refine ⟨x,⟨s,?_⟩,by rw [scan_letters ((strong_raw _).mp s).1,k]⟩
  intro w;rw [w] at k;contradiction
end R5ZSupportBT
