import R5ZFullReadYBill
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFullReadY
open OmegaY.Normalization.Scale Table
open R5Z R5Z.Fee R5Z.Failure.FeeStar R5ZStableScanY
variable {i j k n : ℕ}

def step := push Prod.fst (fun a b : ℕ × Cost => less a.2 b.2)
def light (i : ℕ) (a : ℕ × Cost) := a.1 = i ∧ a.2.1 = 0

theorem light_run {xs : Fees} (h : ∀ a ∈ xs, light i a) (k : ℕ) :
    ∃ ys, xs.foldl step (List.replicate k (deltaFee i)) = ys ++ List.replicate k (deltaFee i) ∧
      ∀ a ∈ ys, light i a := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨[],rfl,by simp⟩
  | append_singleton xs a ih =>
    obtain ⟨ys,e,w⟩ := ih (fun b m => h b (List.mem_append_left _ m))
    have v := h a (by simp)
    let p := fun b : ℕ × Cost => b.1 == a.1 && less b.2 a.2
    have u : p (deltaFee i) = false := by simp [p,deltaFee,less,v.2]
    have r (zs : Fees) : (zs ++ List.replicate k (deltaFee i)).dropWhile p =
        zs.dropWhile p ++ List.replicate k (deltaFee i) := by
      rw [List.dropWhile_append,List.dropWhile_replicate,u,if_neg (by decide : ¬false = true)];split
      next b => rw [List.isEmpty_iff.mp b];rfl
      rfl
    refine ⟨a::ys.dropWhile p,?_,?_⟩
    · rw [List.foldl_append,e,List.foldl_cons,List.foldl_nil,step,push,r];rfl
    intro z m
    rcases List.mem_cons.mp m with rfl|m
    · exact v
    exact w _ ((List.dropWhile_suffix p).subset m)

theorem sweep {xs : Fees} (h : ∀ a ∈ xs, light i a) (k : ℕ) :
    (xs ++ [deltaFee i]).foldl step (List.replicate k (deltaFee i)) =
      List.replicate (k+1) (deltaFee i) := by
  obtain ⟨ys,e,w⟩ := light_run h k
  rw [List.foldl_append,e,List.foldl_cons,List.foldl_nil,step,push,
    List.dropWhile_append_of_pos,List.dropWhile_replicate,List.replicate_succ]
  · simp [less]
  intro a m
  simp [deltaFee,less,(w a m).1,(w a m).2]

def quoteAt (n i : ℕ) (a : Row) := (i,quote n i a)

theorem sweep_section (l : i < n) (b : 2 ≤ j) (v : j < i+2) (k : ℕ) :
    ((sectionAt (i+2) j).map (quoteAt n i)).foldl step (List.replicate k (deltaFee i)) =
      List.replicate (k+1) (deltaFee i) := by
  let xs := (bare j 0,i+2) :: delays (i+2) j
  have e : sectionAt (i+2) j = xs ++ [(bare j 1,i+2)] := by rw [sectionAt,List.cons_append]
  rw [e,List.map_append,show [(bare j 1,i+2)].map (quoteAt n i) = [deltaFee i] from rfl]
  apply sweep
  intro a m
  obtain ⟨⟨g,q⟩,u,rfl⟩ := List.mem_map.mp m
  have d : g.deg = 0 ∧ Active (i+2) g := by
    rcases List.mem_cons.mp u with w|w
    · cases w;exact ⟨rfl,.inr (.inr (.inl ⟨j,b,v.le,.inl rfl⟩))⟩
    obtain ⟨r,y,z,w⟩ := (delay_mem v.le).mp w
    cases w;exact ⟨rfl,.inr (.inr (.inr ⟨j,r,b,y,z,rfl⟩))⟩
  obtain ⟨c,t⟩ := low_cost l d.2
  simp [light,quoteAt,quote,d.1,t]

theorem sweep_body (l : i < n) (w : k ≤ i) :
    ((body (i+2) k).map (quoteAt n i)).foldl step [] = List.replicate k (deltaFee i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have b : body (i+2) (k+1) = body (i+2) k ++ sectionAt (i+2) (2+k) := by
      simp [body,List.range'_1_concat]
    rw [b,List.map_append,List.foldl_append,ih (by omega),sweep_section l (by omega) (by omega)]

def costs (n i : ℕ) := ((body (i+2) i).map (billed n i)) ++ rest n i

def renumber (i : ℕ) (c : ℕ × Cost) := (i,c.2)

def normal (n i : ℕ) : Fees := List.replicate i (deltaFee i) ++
  [if i+1 < n then deltaFee i else (i,0,1)]

theorem grouped (l : i < n) :
    group Prod.fst (fun a b : ℕ × Cost => less a.2 b.2) ((costs n i).map (renumber i)) =
      normal n i := by
  change (((costs n i).map (renumber i)).foldl step []).reverse = _
  rw [costs,List.map_append,List.foldl_append,List.map_map]
  change ((((rest n i).map (renumber i)).foldl step
    (((body (i+2) i).map (quoteAt n i)).foldl step []))).reverse = _
  rw [sweep_body l le_rfl,normal,rest];split
  · rw [show [(i+2,highest i),deltaFee (i+2)].map (renumber i) = [(i,highest i)] ++ [deltaFee i] from rfl,
       sweep (by simp [light,highest]),List.reverse_replicate,List.replicate_succ']
  simp [step,push,renumber,deltaFee,less]

def payments (n i : ℕ) : List (ℕ × YPacket) := List.replicate i (i,up (1,0)) ++
  [(i,if i+1 < n then up (1,0) else up (0,1))]

theorem pack (l : i < n) : packFees (path i) (costs n i) = some (payments n i) := by
  let rank : ℕ × Cost → Option (ℕ × Cost) := fun a : ℕ × Cost => do
    guard (a.1 ∈ path i)
    pure ((path i).idxOf a.1,a.2)
  have p : (costs n i).mapM rank = some ((costs n i).map (renumber i)) := by
    apply map_some
    intro a m
    have eq : a.1 = i+2 := by
      rcases List.mem_append.mp m with w|w
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp w; rfl
      unfold rest at w;split at w <;> simp [deltaFee] at w
      · rcases w with rfl|rfl <;> rfl
      rw [w]
    simp [rank,eq,guard,here,index,renumber]
  let convert := fun a : ℕ × Cost => (a.1,up a.2)
  have m : (normal n i).mapM (fun a => do return (a.1,← material a.2)) =
      some ((normal n i).map convert) := by
    apply map_some
    intro a ha
    rcases List.mem_append.mp ha with w|w
    · obtain rfl := (List.mem_replicate.mp w).2;rfl
    obtain rfl := List.mem_singleton.mp w;split <;> rfl
  change ((costs n i).mapM rank).bind _ = _
  rw [p,Option.bind_some,grouped l,m,normal,List.map_append,List.map_replicate]
  unfold payments;split <;> rfl
end R5ZFullReadY
