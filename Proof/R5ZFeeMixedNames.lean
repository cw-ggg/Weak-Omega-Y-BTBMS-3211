import R5ZFeeTreeWindow
import R5ZFeeTreePacket
import R5ZFeeActiveBare
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m : ℕ} {h g : Addr}

theorem ground_direct (p : Pays (col A i) ground r) : Direct A r i := by
  refine ⟨⟨_,p.1⟩,?_⟩
  rintro j ⟨g,v⟩
  have a := ground_le (Table.valid v)
  exact p.2 (Table.lower v ((Table.localize (g:=ground) v (Nat.zero_le _) a).mpr (Table.root p.1)) a)

theorem names (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 i) (e : parents A i = r::y::(parents A i).drop 2) :
    Pays (col A i) ground r ∧ Pays (col A i) secondRow y ∧
    ∀ k ∈ (parents A i).drop 1, k ∈ pathOf A i ∧ unrank A r (positionOf A k) = k := by
  obtain ⟨a,b,w⟩ := s.two o z
  have t := rows_parents A i
  rw [w,List.map_cons,List.map_cons] at t
  obtain ⟨rfl,u⟩ := List.cons.inj (t.trans e)
  obtain ⟨rfl,_⟩ := List.cons.inj u
  have p : Pays (col A i) ground a := mem_rows.mp (by rw [w];exact List.mem_cons_self)
  have l : Pays (col A i) secondRow b := mem_rows.mp (by rw [w];exact List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨p,l,?_⟩
  intro k v
  have c : k ∈ pathOf A i := by
    rw [← t,List.drop_succ_cons,List.drop_zero] at v
    rcases List.mem_cons.mp v with rfl|v
    · rw [(s.chain o z l).2];simp
    obtain ⟨b,w,rfl⟩ := List.mem_map.mp v
    obtain ⟨u,y⟩ := List.mem_filter.mp w
    exact (s.supplied o z (mem_rows.mp u).1 (of_decide_eq_true y)).2
  refine ⟨c,?_⟩
  have v := ((s.path_iff o z).mp c).2
  rcases ((ground_direct p).2 ⟨_,v⟩).eq_or_lt with rfl|u
  · exact unrank_end _ _
  apply unrank_pos
  exact path_mem.mpr ⟨u,(public_in_path c).imp_right fun b => ⟨b,s.ground_chain o v p.1 u⟩⟩

theorem parts (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 i) :
    ∃ r y, parents A i = r::y::(parents A i).drop 2 := by
  obtain ⟨a,b,w⟩ := s.two o z
  exact ⟨a,b,by rw [←rows_parents,w];rfl⟩

theorem same_path (e : A.Same B n) (l : i < n) : pathOf A i = pathOf B i := by
  apply (path_sorted _ _).eq_of_mem_iff (path_sorted _ _)
  intro k
  rw [path_mem,path_mem,enabled,enabled]
  exact and_congr_right fun u => or_congr_right (and_congr (e (u.trans l)) (e l))

theorem public_fixed (z : 2 < x) : publicRow.map (push x d) = publicRow := by
  rw [publicRow,Addr.map_tip,push_left z];rfl

theorem name_move (t : Retain A B (push x d) n) (z : 2 < x) (b : i < n) :
    positionOf B (push x d i) = positionOf A i := by
  have bit ⦃g : Addr⦄ ⦃j k : ℕ⦄ (l : k < n) : B (g.map (push x d)) (push x d j) (push x d k) ↔ A g j k := by
    refine ⟨?_,t.carry l⟩
    intro u
    obtain ⟨a,h,p,e,w⟩ := t.only l u
    obtain rfl := t.strict.injective e
    obtain rfl := (Addr.strict t.strict).injective w
    exact p
  have eq : pathOf B (push x d i) = (pathOf A i).map (push x d) := by
    apply (path_sorted _ _).eq_of_mem_iff ((path_sorted _ _).map _ (fun _ _ h => t.strict h))
    intro j
    rw [path_mem,List.mem_map]
    have same (k) (l : k < i) : enabled B (push x d i) (push x d k) ↔ enabled A i k := by
      have c := bit (g:=publicRow) (j:=2) (l.trans b)
      have e := bit (g:=secondRow) (j:=k) b
      rw [public_fixed z,push_left z] at c
      rw [second_fixed z.le] at e
      have f : push x d k = 2 ↔ k = 2 := by
        conv => lhs;rhs;rw [←push_left z (d:=d)]
        exact t.strict.injective.eq_iff
      rw [enabled,enabled,f,c,e]
    constructor
    · intro h
      obtain ⟨k,rfl⟩ : ∃ k, push x d k = j := by
        rcases h.2 with rfl|u
        · exact ⟨_,push_left z⟩
        obtain ⟨k,_,_,e,_⟩ := t.only b u.2
        exact ⟨_,e.symm⟩
      have l := t.strict.lt_iff_lt.mp h.1
      exact ⟨k,path_mem.mpr ⟨l,(same _ l).mp h.2⟩,rfl⟩
    rintro ⟨k,p,rfl⟩
    obtain ⟨l,a⟩ := path_mem.mp p
    exact ⟨t.strict l,(same _ l).mpr a⟩
  rw [positionOf,positionOf,eq,List.length_map]
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
