import R5ZFullReadYStack
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFullReadY
open R5Z R5Z.Fee R5Z.Failure.FeeStar R5ZStableScanY R5ZStableEntryY
open R5ZTipStruct (Tree Packet)
open R5Series.Figure.Affine (num)
open R5ZZoneYRun R5ZYLiftPosition
variable {i k n : ℕ} {d : Y} {X : Type}

def batchFee (zero unit : X) (n i : ℕ) : List (ℕ × Packet X) :=
  let both : Packet X := .mk [plain zero] zero
  List.replicate i (i,both) ++ [(i,if i+1 < n then both else .mk [] unit)]

def tower (zero unit : X) (n : ℕ) : ℕ → ℕ → List (Tree X) :=
  Nat.rec (motive := fun _ => ℕ → List (Tree X)) (fun _ => [])
    (fun _ recTower i => [.mk (.odd i (batchFee zero unit n i) (recTower (i+1))) (.mk [] zero)])

theorem tower_succ (x y : X) (n k i : ℕ) : tower x y n (k+1) i =
    [.mk (.odd i (batchFee x y n i) (tower x y n k (i+1))) (.mk [] x)] := rfl

theorem packet_zero (y : Y) (b : Book) (j i : ℕ) (p : List ℕ) :
    packet y b j 0 i p = if i = j then some empty else none := rfl

theorem packet_step (y : Y) (b : Book) (j k i : ℕ) (p : List ℕ) :
    packet y b j (k+1) i p = if i = j then some empty else do
      let t ← child y b i j p (packet y b j k)
      return .mk [t] [] := rfl

def forestY (n : ℕ) := tower [] ([1] : Y) n n 0

theorem span (m : d.length = n+1) (u : Spaced d) (l : i < n) :
    ystop (fullHead d) (i+3) = n+3 ∧ num (fullHead d) (i+2) + 1 < num (fullHead d) (i+3) := by
  have v {j : ℕ} (h : j ≤ n) : num (fullHead d) (j+2) = d[j]'(by omega) := by
    change d[j]?.getD 0 = _
    rw [List.getElem?_eq_getElem (by omega)];rfl
  have w := List.pairwise_iff_getElem.mp u
  rw [v l.le,v (j:=i+1) l]
  refine ⟨?_,by have := w i (i+1) (by omega) (by omega) (by omega);omega⟩
  have all (p : ℕ → Bool) (xs : Y) (a : ∀ x ∈ xs, p x = true) : xs.takeWhile p = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.takeWhile_cons,if_pos (a _ List.mem_cons_self),ih (fun _ k => a _ (.tail _ k))]
  rw [ystop,v (j:=i+1) l,all]
  · rw [List.length_drop,fullHead,List.length_cons,List.length_cons];omega
  intro a t
  change a ∈ d.drop (i+2) at t
  obtain ⟨j,h,rfl⟩ := List.mem_drop_iff_getElem.mp t
  have y := w (i+1) (i+2+j) (by omega) (by omega) (by omega)
  exact decide_eq_true (by omega)

theorem correct_child (m : d.length = n+1) (u : Spaced d) (l : i < n)
    (below : ℕ → List ℕ → Option YPacket)
    (r : below (i+4) (path (i+1)) = some (.mk (tower [] ([1] : Y) n k (i+1)) [])) :
    child (fullHead d) (spine n) (i+3) (n+3) (path i) below =
      some (.mk (.odd i (payments n i) (tower [] [1] n k (i+1))) empty) := by
  have p : (path i).getLast? = some (i+2) := by
    rw [path,List.getLast?_range',if_neg (by omega),show 2+(i+1)-1 = i+2 by omega]
  have z : path i ++ [i+3] = path (i+1) := by rw [path,path,List.range'_1_concat (n:=i+1),show 2+(i+1) = i+3 by omega]
  have v : (line (i+2)).take 2 = [(ground,i+2),(secondRow,i+2)] := by rw [finish];rfl
  have w : (line (i+2)).all (fun a => a.2 == i+2) = true :=
    List.all_eq_true.mpr fun _ x => beq_iff_eq.mpr (same x)
  have a : (publicRow,i+2) ∈ line (i+2) := line_mem.mpr
    ⟨.inr (.inr (.inl ⟨2,le_rfl,by omega,.inl rfl⟩)),rfl⟩
  have b : receive (spine n) (i+3) 2 (path i) = some (costs n i) := all_receive l
  have y : (path i).length - 1 = i := by simp [path]
  obtain ⟨h,g⟩ := span m u l
  simp only [child,p,spine_at l,last,Option.bind_eq_bind,Option.bind_some,guard,h,g,v,w,a,b,
    OmegaY.Normalization.Scale.Table.bare,OmegaY.Normalization.Scale.Addr.q,Option.pure_def,and_self,if_true,pack l,all_stop l,z,r,y]
  cases k with
  | zero => rfl
  | succ k =>
    rw [tower,R5ZStableScanY.charged,List.takeWhile_cons,List.dropWhile_cons,if_pos,if_pos] <;>
      first | rfl | exact decide_eq_true (show 2*i+1 < 2*(i+1)+1 by omega)

theorem correct_packet (m : d.length = n+1) (u : Spaced d) (e : i+k = n) :
    packet (fullHead d) (spine n) (n+3) k (i+3) (path i) = some (.mk (tower [] [1] n k i) []) := by
  induction k generalizing i with
  | zero => rw [packet_zero,if_pos (by omega)];rfl
  | succ k ih =>
    have v := correct_child m u (by omega : i < n) _ (ih (i:=i+1) (by omega))
    rw [packet_step,if_neg (by omega),v];rfl

theorem read_spine (l : 1 ≤ n) (m : d.length = n+1) (u : Spaced d)
    (j : LetterRun.entry (b n) = [d]) : read d = some (forestY n) := by
  obtain ⟨s,e,a,_⟩ := chain l j
  rw [e] at a
  have k : (fullHead d).length = n+3 := by simp [fullHead,m]
  have z : packet (fullHead d) (spine n) (n+3) n 3 [2] = some (.mk (forestY n) []) :=
    correct_packet m u (Nat.zero_add _)
  have g : (forestY n).all (fun t => grade t == 1) := by
    cases n <;> rfl
  simp only [read,actual_spine l j,readBook,k,Nat.add_sub_cancel,z,guard,a,g,if_true,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def];rfl

theorem family (hn : 2 ≤ n) : ∃ d, LetterRun.entry (b n) = [d] ∧ d.length = n+1 ∧
    R5ZHeadWF.yFace.Fin d ∧ R5ZStableY.stable d = true ∧ supportLeaves d = [] ∧
    read d = some (forestY n) := by
  obtain ⟨d,j,m,_,u,_,v,f,h,_⟩ := all_calls hn
  exact ⟨d,j,m,f,h,v,read_spine (by omega) m u j⟩
end R5ZFullReadY
