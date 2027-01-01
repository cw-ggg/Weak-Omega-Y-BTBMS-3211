import R5ZRaiseDescBTTree
set_option maxHeartbeats 1900000
namespace R5ZRaiseDescBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaisedBT
open R5ZTreeBT (head low layer tree packet book raiseHead Blocks)
open R5Z.Cantor (Named)
open R5ZBTMaterial (paintAll)
variable {d e y h : Forest} {cs ds bs : List Column} {c : Column} {p q r i n : ℕ}
  {s t : Forward} {f : ℕ → ℕ} {w : Layer} {b : Book}

def Kid (s : Forward) (n : ℕ) (cs : List Column) (e : Forest) :=
  ∃ w ∈ (read true s n cs).2, e ∈ w.kids

def Bound (s : Forward) (n : ℕ) (cs ds : List Column) : Prop :=
  vis ds ≤ vis cs ∧ ∀ e, Kid s n cs e → size e < vis cs ∧ vis ds < vis cs

theorem rowsBound (es : Slots) (u : ∀ a ∈ es, Bound s n a.2.1.cols a.2.2.cols) :
    rowSize (dst f es) ≤ rowSize (src es) ∧
    ∀ a ∈ es, ∀ e, Kid s n a.2.1.cols e → size e < rowSize (src es) ∧ rowSize (dst f es) < rowSize (src es) := by
  induction es with
  | nil => exact ⟨le_rfl,fun _ m => (List.not_mem_nil m).elim⟩
  | cons a es ih =>
    obtain ⟨⟨ha,ka⟩,l⟩ := List.forall_mem_cons.mp u
    obtain ⟨ht,kt⟩ := ih l
    rw [show rowSize (src (a::es)) = vis a.2.1.cols + rowSize (src es) from rfl,
      show rowSize (dst f (a::es)) = vis a.2.2.cols + rowSize (dst f es) from rfl]
    refine ⟨by omega,?_⟩
    intro x m e k
    rcases List.mem_cons.mp m with rfl|j
    · have := ka e k;omega
    have := kt _ j e k;omega

theorem alignBound (a : Align (Charged b) s t f n cs ds) (l : Link s t f) : Bound s n cs ds := by
  induction a with
  | nil =>
    refine ⟨le_rfl,?_⟩;rintro e ⟨w,m,_⟩;rw [read_nil] at m;contradiction
  | @keep s t f n cs ds es g k _ _ _ ir it =>
    have u : port (src es) = none := by
      cases j : port (src es) with
      | none => rfl
      | some => rw [port_iff.mp j] at g;contradiction
    obtain ⟨ht,kt⟩ := it (l.push _)
    obtain ⟨hr,kr⟩ := rowsBound (f:=f) es (fun x m => ir x m (l.push _))
    rw [Bound,keep u,keep k]
    refine ⟨by omega,?_⟩
    rintro e ⟨w,m,j⟩
    rw [read_cons,g] at m
    rcases List.mem_append.mp m with v|v
    · obtain ⟨x,m,r⟩ := row_in (s:=s) (n:=n) (c:=src es) v
      obtain ⟨a,k,rfl⟩ := List.mem_map.mp m
      have := kr _ k e ⟨w,r,j⟩;omega
    have := kt e ⟨w,v,j⟩;omega
  | @gap s t f n cs ds p c as bs w live g inv charge ex ey _ ih =>
    obtain ⟨ht,kt⟩ := ih (l.skip _ _)
    have bl := charge.ready.shape.blocks;rw [charge.ready.back] at bl
    have hi := R5ZTreeBT.put_high live.lt bl
    rw [inv] at hi
    obtain ⟨st,en⟩ := split_segment (List.forall_mem_cons.mp hi).2 ex
    have j : 0 < vis (putLayer s.length p w) := pos (by rw [inv];simp)
    rw [Bound,weak,(split_paint (l.live live).lt _ ey).2,← List.cons_append,add_above hi ex,← inv]
    refine ⟨by omega,?_⟩
    rintro e ⟨v,m,k⟩
    rw [inv,List.cons_append,read_cons,g] at m
    change v ∈ peel s.length p (c :: segment p (as ++ cs)) ::
      (read true (skip s (c :: segment p (as ++ cs)).length) n ((as ++ cs).dropWhile (stays p))).2 at m
    rw [st,en,← inv,R5ZTreeBT.peel_put live.lt bl,inv,List.length_cons] at m
    rcases List.mem_cons.mp m with rfl|m
    · have := putSize bl live.lt k;omega
    have := kt e ⟨v,m,k⟩;omega

theorem highSize (a : Raised b d y) (m : h ∈ (book d).high) : size h < size d := by
  have g := (Named.covers R5Z.Cantor.Codec.forest_ready (R5ZTreeBT.input_packets a.block)).high h
  obtain ⟨t,k,q⟩ := List.mem_flatMap.mp (g.mp m)
  obtain ⟨w,l,rfl⟩ := List.mem_map.mp k
  have kids := (R5ZTreeBT.supplied_packets a.block l).2.1
  obtain ⟨e,j,k⟩ := owner kids q
  have z : size e < size d := ((alignBound a.align start_link).2 e ⟨w,l,j⟩).1
  rcases treeSize (kids _ j) k with t|rfl
  · exact t.trans z
  exact z

end R5ZRaiseDescBT
