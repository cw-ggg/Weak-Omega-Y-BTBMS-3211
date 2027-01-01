import R5ZFullReadYSpine
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFullReadY
open OmegaY.Normalization.Scale Table
open R5Z R5Z.Fee R5Z.Failure.FeeStar
variable {i j k q n : ℕ} {g : Addr} {a : Row}

def delays (i j : ℕ) := (List.range' (j+1) (i-j)).map fun k => ((bare j 1).tip k 0,i)

def sectionAt (i j : ℕ) := (bare j 0,i) :: (delays i j ++ [(bare j 1,i)])

def body (i n : ℕ) := (List.range' 2 n).flatMap (sectionAt i)

def header (i : ℕ) : List Row := [(ground,i),(secondRow,i)]

theorem delay_mem (l : j ≤ i) : a ∈ delays i j ↔
    ∃ k, j < k ∧ k ≤ i ∧ a = ((bare j 1).tip k 0,i) := by
  simp only [delays,List.mem_map,List.mem_range'_1]
  exact exists_congr fun k => by rw [and_assoc]; exact and_congr Iff.rfl (and_congr (by omega) eq_comm)

theorem section_mem (l : j ≤ i) : a ∈ sectionAt i j ↔ a = (bare j 0,i) ∨
    (∃ k, j < k ∧ k ≤ i ∧ a = ((bare j 1).tip k 0,i)) ∨ a = (bare j 1,i) := by
  rw [sectionAt,List.mem_cons,List.mem_append,List.mem_singleton,delay_mem l]

theorem delay_gt (l : j < k) : bare j 0 < (bare j 1).tip k 0 :=
  Addr.lt_tip (h:=bare j 0) ⟨trivial,Nat.zero_le _,trivial⟩ l (bare_mono j (by decide)) _

theorem bounds (l : j ≤ i) (m : a ∈ sectionAt i j) : bare j 0 ≤ a.1 ∧ a.1 ≤ bare j 1 := by
  rcases (section_mem l).mp m with rfl|⟨k,t,_,rfl⟩|rfl
  · exact ⟨le_rfl,(bare_mono j).monotone (by decide)⟩
  · exact ⟨(delay_gt t).le,(Addr.tip_lt _ _ _).le⟩
  exact ⟨(bare_mono j).monotone (by decide),le_rfl⟩

theorem section_asc (l : j ≤ i) : (sectionAt i j).Pairwise Asc := by
  rw [sectionAt,List.pairwise_cons,List.pairwise_append]
  refine ⟨?_,?_,List.pairwise_singleton _ _,?_⟩
  · intro a m
    rw [List.mem_append,delay_mem l,List.mem_singleton] at m
    rcases m with ⟨k,t,_,rfl⟩|rfl
    · exact delay_gt t
    exact bare_mono j (by decide)
  · apply List.pairwise_map.mpr
    exact (List.pairwise_lt_range' 1).imp fun t => Addr.tip_left _ t _ _
  intro a m b v
  obtain ⟨k,_,_,rfl⟩ := (delay_mem l).mp m
  obtain rfl := List.mem_singleton.mp v
  exact Addr.tip_lt _ _ _

theorem book_line (n : ℕ) : line (n+2) = header (n+2) ++ body (n+2) (n+1) := by
  let i := n+2
  letI : Std.Antisymm Asc := ⟨fun _ _ h e => (lt_asymm h e).elim⟩
  letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
  have b {j : ℕ} : j ∈ List.range' 2 (n+1) ↔ 2 ≤ j ∧ j ≤ i := by
    rw [List.mem_range'_1];unfold i;omega
  refine List.Pairwise.eq_of_mem_iff (line_asc _) (List.pairwise_append.mpr ⟨?_,?_,?_⟩) ?_
  · exact List.pairwise_cons.mpr ⟨by intro a m;obtain rfl := List.mem_singleton.mp m;exact first_lt,
      List.pairwise_singleton _ _⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun j m => section_asc (b.mp m).2,?_⟩
    apply (List.pairwise_lt_range' 1).imp_of_mem
    intro j k u v t x hx y hy
    exact ((bounds (b.mp u).2 hx).2.trans_lt (Addr.tip_left _ t _ _)).trans_le (bounds (b.mp v).2 hy).1
  · intro x u y v
    obtain ⟨j,t,m⟩ := List.mem_flatMap.mp v
    have z : secondRow < y.1 := (Addr.tip_left .sky (b.mp t).1 0 0).trans_le (bounds (b.mp t).2 m).1
    rcases List.mem_cons.mp u with rfl|u
    · exact first_lt.trans z
    obtain rfl := List.mem_singleton.mp u;exact z
  rintro ⟨g,q⟩
  rw [line_mem,List.mem_append,body,List.mem_flatMap]
  constructor
  · rintro ⟨h,rfl⟩
    rcases h with rfl|rfl|⟨j,l,t,h⟩|⟨j,k,l,u,w,rfl⟩
    · exact .inl List.mem_cons_self
    · exact .inl (.tail _ List.mem_cons_self)
    · refine .inr ⟨j,b.mpr ⟨l,t⟩,(section_mem t).mpr ?_⟩
      rcases h with rfl|rfl;exact .inl rfl;exact .inr (.inr rfl)
    have t := u.le.trans w
    exact .inr ⟨j,b.mpr ⟨l,t⟩,(section_mem t).mpr (.inr (.inl ⟨k,u,w,rfl⟩))⟩
  rintro (h|⟨j,t,m⟩)
  · simp [header] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact ⟨.inl rfl,rfl⟩;exact ⟨.inr (.inl rfl),rfl⟩
  obtain ⟨l,z⟩ := b.mp t
  rcases (section_mem z).mp m with e|⟨k,u,w,e⟩|e
  · cases e;exact ⟨.inr (.inr (.inl ⟨j,l,z,.inl rfl⟩)),rfl⟩
  · cases e;exact ⟨.inr (.inr (.inr ⟨j,k,l,u,w,rfl⟩)),rfl⟩
  cases e;exact ⟨.inr (.inr (.inl ⟨j,l,z,.inr rfl⟩)),rfl⟩

theorem finish (i : ℕ) : line (i+2) = header (i+2) ++ body (i+2) i ++
    [(bare (i+2) 0,i+2),(bare (i+2) 1,i+2)] := by
  rw [book_line,body,body,List.range'_1_concat,List.flatMap_append,Nat.add_comm 2 i]
  simp [sectionAt,delays]

theorem last (i : ℕ) : (line (i+2)).getLast? = some (bare (i+2) 1,i+2) := by
  rw [finish,List.getLast?_append];rfl

theorem same (m : a ∈ line i) : a.2 = i := by
  obtain ⟨h,k⟩ := a;exact (line_mem.mp m).2

theorem all_plus (l : i+1 < n) : plus (spine n) (i+3) = true := by
  rw [plus,spine_at l,List.any_eq_true]
  exact ⟨(secondRow,i+3),line_mem.mpr ⟨.inr (.inl rfl),rfl⟩,decide_eq_true ⟨rfl,le_rfl⟩⟩

theorem all_stop (l : i < n) : stop (i+3) (spine n) = some (i+4) := by
  rcases (show i+1 ≤ n from l).eq_or_lt with rfl|t
  · rw [stop,spine_end];rfl
  rw [stop,all_plus t];simp

theorem hit {r : List Row} (u : r.Pairwise Asc) (a : (g,q) ∈ r)
    (b : r.getLast? ≠ some (g,q)) :
    let t := r.findIdx fun z => decide (g ≤ z.1)
    t+1 < r.length ∧ r[t]? = some (g,q) := by
  obtain ⟨k,l,e⟩ := List.mem_iff_getElem.mp a
  have v : r.findIdx (fun z => decide (g ≤ z.1)) = k := by
    apply (List.findIdx_eq l).mpr
    refine ⟨by rw [e];simp,fun j t => decide_eq_false ?_⟩
    have w := List.pairwise_iff_getElem.mp u j k (by omega) l t
    rw [e] at w;exact w.not_ge
  have z := (List.getElem?_eq_getElem l).trans (congrArg some e)
  dsimp only;rw [v];refine ⟨?_,z⟩
  by_contra w
  rw [List.getLast?_eq_getElem?,show r.length - 1 = k by omega] at b;exact b z

theorem all_link (i : ℕ) : ∃ f t,
    link (bare (i+2) 1) (i+3) (line (i+3)) = some (f,t) ∧
    (line (i+3))[t]? = some (bare (i+2) 1,i+3) := by
  let h := bare (i+2) 1
  have a : (h,i+3) ∈ line (i+3) := line_mem.mpr
    ⟨.inr (.inr (.inl ⟨i+2,by omega,by omega,.inr rfl⟩)),rfl⟩
  have b : (line (i+3)).getLast? ≠ some (h,i+3) := by
    rw [last (i+1)];simp [h,bare]
  obtain ⟨m,e⟩ := hit (line_asc _) a b
  have l : base h (i+3) = h.tip (i+3) 0 := if_pos (Nat.lt_succ_self _)
  have k : (h.tip (i+3) 0,i+3) ∈ line (i+3) := line_mem.mpr
    ⟨.inr (.inr (.inr ⟨i+2,i+3,by omega,by omega,le_rfl,rfl⟩)),rfl⟩
  have z := List.findIdx_lt_length_of_exists (p:=fun a : Row => decide (a.1 = base h (i+3)))
    (xs:=line (i+3)) ⟨_,k,decide_eq_true l.symm⟩
  have v (s : ℕ) : ((line (i+3)).take s).all (fun a => a.2 == i+3) = true :=
    List.all_eq_true.mpr fun _ x => beq_iff_eq.mpr (same (List.mem_of_mem_take x))
  refine ⟨(line (i+3)).findIdx (fun a => decide (a.1 = base h (i+3))),_,?_,e⟩
  change link h _ _ = _
  simp only [link,guard,z,m,v,and_self,if_true];rfl

theorem all_amount (l : i < n) (path : List ℕ) :
    amount (spine n) (i+3) path (line (i+2)) =
      some (if i+1 < n then [(i+2,1,0)] else []) := by
  simp only [amount,last,Option.bind_eq_bind,Option.bind_some,show (bare (i+2) 1).deg = 1 from rfl,
    Nat.one_ne_zero,all_stop l]
  rcases (show i+1 ≤ n from l).eq_or_lt with rfl|t
  · rw [spine_end,if_neg (lt_irrefl _)];rfl
  obtain ⟨f,k,w,e⟩ := all_link i
  have ne : (line (i+3)).isEmpty = false := by rw [finish (i+1)];rfl
  simp only [spine_at t,ne,if_false,w,Option.bind_some,e,if_pos t]
  simp [guard,cap,highest,liftCost,bare,Addr.deg]
end R5ZFullReadY
