import R5ZFullReadYEdge
import R5ZFullReadYPacket
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFullReadY
open OmegaY.Normalization.Scale Table OmegaY.Expansion.Dynamics
open R5Z R5Z.Fee R5Z.Failure.FeeStar R5Z.OY R5ZStableScanY R5ZStableEntryY
open R5ZYLiftPosition R5ZZoneYRun
variable {A : Table} {i j n q : ℕ} {g : Addr} {s : Expr}

/-- 列 i+1 的实地址：两锚，各本名零次、一次，以及每个一次在后续列的全部零次延长。 -/
def Active (i : ℕ) (g : Addr) : Prop :=
  g = ground ∨ g = secondRow ∨
  (∃ j, 2 ≤ j ∧ j ≤ i ∧ (g = bare j 0 ∨ g = bare j 1)) ∨
  ∃ j k, 2 ≤ j ∧ j < k ∧ k ≤ i ∧ g = (bare j 1).tip k 0

theorem pay (e : A.Edge i (i+1) (bare i 1)) (t : A g g.q (i+1)) :
    Pays (col A (i+1)) g i := by
  refine ⟨?_,fun ⦃_⦄ b => Nat.le_of_lt_succ (Table.lt b)⟩
  rcases (Nat.le_of_lt_succ (Table.lt t)).eq_or_lt with l|l
  · rw [l] at t;exact t
  have v := (before t l).le.trans ((bare_mono i).monotone (by decide : 0 ≤ 1))
  have b : A g g.q i := (A.fits _).branch e.bit l v |>.mp t
  exact Table.lower e.bit (Loc.of_bit b) v

theorem copy_bit (e : A.Edge i (i+1) (bare i 1)) (t : A g g.q i) : A g g.q (i+1) :=
  Table.trans t e.bit (Addr.lt_tip (valid t) ((size t).trans (Table.lt t)) (Addr.lt_sky (pos t)) _).le

theorem active_inc (a : Active i g) : Active (i+1) g := by
  rcases a with a|a|⟨j,u,l,t⟩|⟨j,k,u,l,v,t⟩
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr (.inl ⟨j,u,by omega,t⟩))
  exact .inr (.inr (.inr ⟨j,k,u,l,by omega,t⟩))

theorem active_next (e : A.Edge i (i+1) (bare i 1)) (u : 2 ≤ i)
    (prev : ∀ h : Addr, A h h.q i ↔ Active (i-1) h) :
    A g g.q (i+1) ↔ Active i g := by
  constructor
  · intro t
    have v := pay e t
    rcases (loc v.1).atCol with b|⟨H,d,rfl,rfl|b⟩
    · simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using active_inc ((prev g).mp b)
    · have m : d ≤ 1 := (bare_mono i).le_iff_le.mp (e.high v.1)
      exact .inr (.inr (.inl ⟨i,u,le_rfl,by rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;> simp [bare]⟩))
    have l := (Addr.permits_iff (pos b)).mp (valid v.1).2.2
    rcases (prev H).mp b with rfl|rfl|⟨j,w,z,rfl|rfl⟩|⟨j,k,_,_,_,rfl⟩
    all_goals try exact (Nat.not_lt_zero _ l).elim
    change d < 1 at l
    have : d = 0 := by omega
    subst d
    exact .inr (.inr (.inr ⟨j,i,w,by omega,le_rfl,rfl⟩))
  intro a
  by_cases b : Active (i-1) g
  · exact copy_bit e ((prev g).mpr b)
  rcases a with a|a|⟨j,w,z,a⟩|⟨j,k,w,l,z,a⟩
  · exact (b (.inl a)).elim
  · exact (b (.inr (.inl a))).elim
  · have : j = i := by
      by_contra ne;exact b (.inr (.inr (.inl ⟨j,w,by omega,a⟩)))
    subst j
    rcases a with rfl|rfl
    · exact Table.lower e.bit (Loc.head _ _ _) ((bare_mono i).monotone (by decide : 0 ≤ 1))
    exact e.bit
  have : k = i := by
    by_contra ne;exact b (.inr (.inr (.inr ⟨j,k,w,l,by omega,a⟩)))
  subst k;subst g
  have t := (prev (bare j 1)).mpr (.inr (.inr (.inl ⟨j,w,by omega,.inr rfl⟩)))
  exact Table.lower e.bit (Loc.after t (show (bare j 1).permits 0 from Nat.zero_lt_one))
    ((Addr.tip_lt _ _ _).le.trans (Addr.tip_left _ l _ _).le)

theorem active (a : Anchors A) (o : A.Ordered) (c : Chain A n) (t : i ≤ n) (h : Addr) :
    A h h.q (i+2) ↔ Active (i+1) h := by
  induction i generalizing h with
  | zero =>
    constructor
    · intro v
      rcases a.early o v (Table.lt v) with w|w
      · exact .inl w
      exact .inr (.inl w)
    rintro (rfl|rfl|⟨j,v,u,_⟩|⟨j,k,v,u,w,_⟩)
    · exact Table.trans a.first.bit a.second.bit first_lt.le
    · exact a.second.bit
    all_goals omega
  | succ i ih => exact active_next (c i t) (by omega) (ih (by omega))

theorem event_iff (a : s.val.take 3 = [1,2,4]) (c : Chain (code s) n) (l : i < n) :
    (g,q) ∈ eventsAt s.val (i+3) ↔ Active (i+2) g ∧ q = i+2 := by
  rw [actual_rows,mem_rows]
  have v := active (Fee.relative a) (code_order _) c (show i+1 ≤ n from l) g
  constructor
  · intro p
    have m := root p.1
    have w := pay (c i l) m
    exact ⟨v.mp m,le_antisymm (w.2 p.1) (p.2 w.1)⟩
  rintro ⟨b,rfl⟩;exact pay (c i l) (v.mpr b)

def menu (i : ℕ) := [ground,secondRow] ++ (List.range' 2 (i-1)).flatMap fun j =>
  [bare j 0,bare j 1] ++ (List.range' (j+1) (i-j)).map fun k => (bare j 1).tip k 0

theorem in_menu : g ∈ menu i ↔ Active i g := by
  simp only [menu,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap,
    List.mem_range'_1,List.mem_map]
  constructor
  · rintro ((a|a)|⟨j,⟨u,v⟩,t|⟨k,⟨l,w⟩,e⟩⟩)
    · exact .inl a
    · exact .inr (.inl a)
    · exact .inr (.inr (.inl ⟨j,u,by omega,t⟩))
    exact .inr (.inr (.inr ⟨j,k,u,l,by omega,e.symm⟩))
  rintro (a|a|⟨j,u,v,t⟩|⟨j,k,u,l,w,e⟩)
  · exact .inl (.inl a)
  · exact .inl (.inr a)
  · exact .inr ⟨j,⟨u,by omega⟩,.inl t⟩
  exact .inr ⟨j,⟨u,by omega⟩,.inr ⟨k,⟨l,by omega⟩,e.symm⟩⟩

def line (i : ℕ) : List Row :=
  ((menu i).dedup.insertionSort (· ≤ ·)).map fun h => (h,i)

theorem line_mem : (g,q) ∈ line i ↔ Active i g ∧ q = i := by
  simp [line,List.mem_insertionSort,in_menu,eq_comm,and_comm]

theorem line_asc (i : ℕ) : (line i).Pairwise Asc := by
  have d : ((menu i).dedup.insertionSort (· ≤ ·)).Nodup :=
    (List.perm_insertionSort _ _).nodup_iff.mpr (List.nodup_dedup _)
  have l := List.pairwise_insertionSort (· ≤ ·) (menu i).dedup
  apply List.pairwise_map.mpr
  exact (l.and d).imp fun v => lt_of_le_of_ne v.1 v.2

theorem exact_line (a : s.val.take 3 = [1,2,4]) (c : Chain (code s) n) (l : i < n) :
    eventsAt s.val (i+3) = line (i+2) := by
  letI : Std.Antisymm Asc := ⟨fun _ _ h e => (lt_asymm h e).elim⟩
  letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
  have k : (eventsAt s.val (i+3)).Pairwise Asc := by rw [actual_rows];exact rows_asc _ _
  apply List.Pairwise.eq_of_mem_iff k (line_asc _)
  rintro ⟨h,m⟩;rw [event_iff a c l,line_mem]

def spine (n : ℕ) : Book := (List.range n).map fun i => line (i+2)

theorem actual_spine {d : Y} (hn : 1 ≤ n) (j : LetterRun.entry (b n) = [d]) :
    book (fullHead d) = spine n := by
  obtain ⟨s,e,f,l,c⟩ := chain hn j
  change s.val.length = _ at l
  rw [←e,book,l,Nat.add_sub_cancel,List.range'_eq_map_range,List.map_map,spine]
  apply List.map_congr_left
  intro i m
  simp only [Function.comp_apply,Nat.add_comm 3 i];exact exact_line f c (List.mem_range.mp m)

theorem spine_at (l : i < n) : atCol (spine n) (i+3) = line (i+2) := by
  simp [atCol,spine,l]

theorem spine_end (n : ℕ) : atCol (spine n) (n+3) = [] := by simp [atCol,spine]
end R5ZFullReadY
