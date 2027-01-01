import R5ZFrontBTReturnMove

/-! 一次首遇投影及末路复补。非空双裸出口沿真实供应槽退回，含整件复制的附高。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZFrontBTReturn
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
open R5ZSupportBT (removeBase)
variable {n z w i p q u : ℕ} {A B P R T U : Stack} {a b c l : Column} {F G H X J K V : Forest}

/-- 实际位置由上游 View 提供，允许进入任意深度的附高。 -/
def At (z : ℕ) (F X : Forest) :=
  ∃ B u p H, Place z F B (duo u p) H ∧ X = cutBody (z+B.length) H

theorem At.inside (m : (p,F) ∈ a) (v : At (z+P.length+1) F X) (R : Stack) :
    At z (forest (P ++ a::R)) X := by
  obtain ⟨B,u,q,H,t,rfl⟩ := v
  exact ⟨_,_,_,_,R5Z.History.inside R m t,by congr 1;simp;omega⟩

theorem move_duo (w n u p : ℕ) : move w n (duo u p) = duo (shiftVal w n u) (shiftVal w n p) := rfl

theorem unmove_duo (h : move w n c = duo u p) : ∃ v q, c = duo v q := by
  match c with
  | [] => contradiction
  | [_] => simp [move,treeMapCol_eq_map,duo] at h
  | (v,Y)::(r,Z)::cs =>
    simp only [move,treeMapCol_eq_map,List.map_cons,duo,List.cons.injEq,Prod.mk.injEq,List.map_eq_nil_iff] at h
    have a : Y = Tree.empty := R5Z.HistRun.shift_inj w n h.1.2
    have b : Z = Tree.empty := R5Z.HistRun.shift_inj w n h.2.1.2
    exact ⟨v,r,by rw [a,b,h.2.2];rfl⟩

theorem At.moveMany (v : At z F X) (lo : w ≤ z) (n : ℕ) : At (z+n) (shift w n F) X := by
  obtain ⟨B,u,p,H,k,rfl⟩ := v
  have j := k.moveMany lo n
  rw [move_duo] at j
  exact ⟨_,_,_,_,j,by rw [List.length_map,Nat.add_right_comm,insert (by omega)]⟩

theorem none_after (n u p : ℕ) : closeLevel n (duo u p) = [] := by rw [close_eq];rfl

theorem At.copy (made : (closeLevel z a)[i]? = some b) (m : (p,F) ∈ b)
    (v : At (z+(i+1)+1) F X) (ne : X ≠ Tree.empty) :
    ∃ q G, (q,G) ∈ a ∧ At (z+1) G X := by
  obtain ⟨B,u,r,H,⟨t,j,k⟩,rfl⟩ := v
  rcases supply made m k with rfl|⟨_,q,G,W,c,J,slot,h,rfl,y,rfl⟩
  · exact (ne rfl).elim
  obtain ⟨v,o,rfl⟩ := unmove_duo y.symm
  refine ⟨q,G,List.mem_of_getElem? slot,_,_,_,_,⟨t,j,h⟩,?_⟩
  rw [List.length_map,show z+(i+1)+1+W.length = z+1+W.length+(i+1) by omega,insert (by omega)]

theorem body_before (z : ℕ) (P R : Stack) : Before (R5Z.PhysBT.body z P) (R5Z.PhysBT.body z (P ++ R)) := by
  apply Before.columns
  simp only [R5Z.PhysBT.body,Tree.cols,List.takeWhile_append]
  split
  · exact (List.takeWhile_prefix _).trans (List.prefix_append _ _)
  exact List.prefix_refl _

theorem hit_body (h : w < z) (k : ∀ Q, Hit w (original w Q l q H c R) (lastBit Q l p J))
    (d : Last w l p J q H c R) (a : Finish A (lastBit P l p J) (forest (P ++ (l ++ [(p,K)])::T))) :
    Before (cutBody z (R5Z.PhysBT.body z (P ++ (l ++ [(p,K)])::T)))
      (cutBody (z+1) (R5Z.PhysBT.body (z+1) (original w P l q H c R).cols)) := by
  have old := (body_before (z+1) (P.map (move w 1)) ((move w 1 l ++ (q,H)::c)::R)).cut (z+1)
  rw [body_move 1 h.le,insert h.le] at old
  by_cases eq : (P.takeWhile (below z)).length = P.length
  · by_cases test : below z (l ++ [(p,K)]) = true
    · have e := (List.takeWhile_prefix (l:=P) (below z)).eq_of_length eq
      have stay : ((P.map (move w 1)).takeWhile (below (z+1))).length = (P.map (move w 1)).length := by
        have u := congrArg Tree.cols (body_move 1 h.le P)
        rw [R5Z.PhysBT.shift_cols] at u
        simp only [R5Z.PhysBT.body,Tree.cols,e] at u; rw [u]
      have s : Before (lastBit P l p J) (forest (P ++ (l ++ [(p,K)])::T)) := by
        rcases a with a|a
        · rw [a];exact List.prefix_refl _
        exact close_prefix a 0
      have reduced : Hit w (original w P l q H c (R.takeWhile (below (z+1)))) (lastBit P l p J) := by
        cases d with
        | found _ y =>
          rcases y with ⟨rfl,rfl,rfl⟩|⟨rfl,b⟩
          · exact .here _ _ _ _ _
          exact .inside _ _ _ _ _ b
        | whole _ _ _ r => subst R;exact k _
      conv_rhs => rw [original,forest,Tree.cols,R5Z.PhysBT.body,List.takeWhile_append,if_pos stay,
        List.takeWhile_cons,if_pos (d.initial h test)]
      erw [←hit_append h reduced s]
      exact (Before.columns (X:=R5Z.PhysBT.body z _) (Y:=forest _) (List.takeWhile_prefix _)).cut z
    rw [R5Z.PhysBT.body,List.takeWhile_append,if_pos eq,List.takeWhile_cons,if_neg test,List.append_nil]
    rw [R5Z.PhysBT.body,(List.takeWhile_prefix _).eq_of_length eq] at old
    exact old
  rw [R5Z.PhysBT.body,List.takeWhile_append,if_neg eq];exact old

theorem At.split (v : At z (forest R) X) :
    (∃ B u p T, R = B ++ duo u p::T ∧ X = cutBody (z+B.length) (R5Z.PhysBT.body (z+B.length) T)) ∨
    ∃ P a T p F, R = P ++ a::T ∧ (p,F) ∈ a ∧ At (z+P.length+1) F X := by
  obtain ⟨B,u,p,H,k,rfl⟩ := v
  rcases k.cases' with ⟨_,m,rfl⟩|⟨_,_,_,_,_,_,m,h,y,rfl⟩
  · exact .inl ⟨_,_,_,_,m,rfl⟩
  exact .inr ⟨_,_,_,_,_,m,h,_,_,_,_,y,by congr 1;simp;omega⟩

def From (z : ℕ) (V X : Forest) := ∃ Y, At z V Y ∧ Before X Y

theorem From.inside (m : (p,F) ∈ a) (v : From (z+P.length+1) F X) (R : Stack) :
    From z (forest (P ++ a::R)) X := by
  obtain ⟨Y,b,g⟩ := v
  exact ⟨Y,b.inside m R,g⟩

theorem from_slot (lo : w ≤ z) (m : (p,F) ∈ l) (y : At (z+P.length+1) F X)
    (a : Column) (T : Stack) : From (z+1) (forest (P.map (move w 1) ++ (move w 1 l ++ a)::T)) X := by
  have mm : (shiftVal w 1 p,shift w 1 F) ∈ move w 1 l ++ a := by
    rw [move,mapCol_eq_map];exact List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  refine ⟨X,At.inside mm ?_ T,List.prefix_refl _⟩
  rw [List.length_map,Nat.add_right_comm z 1 P.length]
  exact y.moveMany (by omega) 1

theorem from_low (lo : w < A.length) (k : ∀ Q, Hit w (original w Q l q H c R) (lastBit Q l p J))
    (d : Last w l p J q H c R) (e : Finish A (lastBit P l p J) (forest (P ++ (l ++ [(p,K)])::T)))
    (h : T = [] ∨ T = closeLevel (A.length+P.length) (l ++ [(p,K)]))
    (m : P ++ (l ++ [(p,K)])::T = B ++ duo u i::U)
    (ne : cutBody (A.length+B.length) (R5Z.PhysBT.body (A.length+B.length) U) ≠ Tree.empty) :
    From (A.length+1) (original w P l q H c R)
      (cutBody (A.length+B.length) (R5Z.PhysBT.body (A.length+B.length) U)) := by
  rcases locate m with ⟨W,rfl,rfl⟩|⟨rfl,j,rfl⟩|⟨W,rfl,b⟩
  · rw [original,List.map_append,List.map_cons,move_duo,List.append_assoc,List.cons_append]
    let Z := B ++ [duo u i]
    rw [show B ++ duo u i::W = Z ++ W by simp [Z]] at e
    have g := hit_body (z:=A.length+B.length) (by omega) k d (remove_pre e)
    refine ⟨_,⟨_,_,_,_,here _ _ _ _,rfl⟩,?_⟩
    rw [List.length_map,Nat.add_right_comm];exact g
  · rw [← j,none_after] at h
    rcases h with rfl|rfl <;> exact (ne rfl).elim
  rcases h with rfl|rfl
  · simp at b
  rw [chain_tail b,none_after] at ne;exact (ne rfl).elim

theorem from_inside (lo : w < A.length)
    (h : T = [] ∨ T = closeLevel (A.length+P.length) (l ++ [(p,K)]))
    (last : ∀ v F, (v,F) ∈ l ++ [(p,K)] → At (A.length+P.length+1) F X → From (A.length+1) (original w P l q H c R) X)
    (m : P ++ (l ++ [(p,K)])::T = B ++ b::U) (r : (i,V) ∈ b)
    (y : At (A.length+B.length+1) V X) (ne : X ≠ Tree.empty) :
    From (A.length+1) (original w P l q H c R) X := by
  rcases locate m with ⟨W,rfl,_⟩|⟨rfl,rfl,rfl⟩|⟨W,rfl,t⟩
  · rw [original,List.map_append,List.map_cons,List.append_assoc,List.cons_append]
    have mm : (shiftVal w 1 i,shift w 1 V) ∈ move w 1 b := by
      rw [move,mapCol_eq_map];exact List.mem_map.mpr ⟨_,r,rfl⟩
    refine ⟨X,At.inside mm ?_ _,List.prefix_refl _⟩
    rw [List.length_map,Nat.add_right_comm A.length 1 B.length]
    exact y.moveMany (by omega) 1
  · exact last _ _ r y
  rcases h with rfl|rfl
  · simp at t
  have made : (closeLevel (A.length+P.length) (l ++ [(p,K)]))[W.length]? = some b := by
    rw [t,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  rw [show A.length+(P ++ [l ++ [(p,K)]] ++ W).length+1 =
      A.length+P.length+(W.length+1)+1 by simp;omega] at y
  obtain ⟨_,_,slot,place⟩ := At.copy made r y ne
  exact last _ _ slot place

theorem hit_step (lo : w < A.length)
    (k : ∀ Q, Hit w (original w Q l q H c R) (lastBit Q l p J))
    (d : Last w l p J q H c R) (e : Finish A (lastBit P l p J) G)
    (ih : ∀ K, Finish (A ++ P ++ [l ++ [(p,K)]]) J K → At (A.length+P.length+1) K X →
      From (A.length+P.length+1+1) H X)
    (v : At A.length G X) (ne : X ≠ Tree.empty) : From (A.length+1) (original w P l q H c R) X := by
  obtain ⟨K,_,b,f⟩ := finish_split e
  obtain ⟨T,rfl,t⟩ := f.split
  rcases v.split with ⟨_,_,_,_,m,rfl⟩|⟨_,_,_,_,_,m,r,y⟩
  · exact from_low lo k d e t m ne
  refine from_inside lo t ?_ m r y ne
  intro i V member val
  rcases List.mem_append.mp member with a|a
  · exact from_slot lo.le a val _ _
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp a)
  have j : (q,H) ∈ move w 1 l ++ (q,H)::c := by simp
  apply From.inside j
  rw [List.length_map,Nat.add_right_comm A.length 1 P.length]
  exact ih _ b val

theorem hit_from (lo : w < A.length) (k : Hit w V J) (e : Finish A J G)
    (v : At A.length G X) (ne : X ≠ Tree.empty) : From (A.length+1) V X := by
  induction k generalizing A G with
  | here P l H c R =>
    have b := fun Q => Hit.here (w:=w) Q l H c R
    refine hit_step lo b (.found b (.inl ⟨rfl,rfl,rfl⟩)) e ?_ v ne
    rintro K a ⟨B,u,p,Y,r,_⟩
    have eq : K = Tree.empty := a.elim id (fun a => Protect.close_same a .empty)
    exact (place_present r eq).elim
  | inside P l p c R h ih =>
    have b := fun Q => Hit.inside Q l p c R h
    refine hit_step lo b (.found b (.inr ⟨rfl,h⟩)) e ?_ v ne
    intro K a t
    have el : (A ++ P ++ [l ++ [(p,K)]]).length = A.length+P.length+1 := by simp [Nat.add_assoc]
    rw [←el] at t ⊢
    exact ih (by omega) a t

theorem projected_from (a : Insertion w A T) (f : Formed V) (s : Sealed T V)
    (cl : Closes A (project w V) G) (v : At A.length G X) (ne : X ≠ Tree.empty) : From T.length V X := by
  rw [a.len]
  rcases crop w f with ⟨Y,rfl⟩|⟨Y,h⟩
  · rw [project_shift] at cl
    have eq := Protect.close_same (a.close cl) (sealed_close s f)
    obtain rfl := R5Z.HistRun.shift_inj w 1 eq
    exact ⟨_,v.moveMany a.size.le 1,List.prefix_refl _⟩
  rw [h.project] at cl
  exact hit_from a.size h (.inr cl) v ne

theorem At.extend (v : At z F X) (e : F.cols <+: G.cols) : From z G X := by
  obtain ⟨P⟩ := F;obtain ⟨T⟩ := G
  obtain ⟨R,eq⟩ := e
  change P ++ R = T at eq;subst T
  rcases v.split with ⟨B,u,p,L,rfl,rfl⟩|⟨B,a,L,p,H,rfl,m,y⟩
  · rw [List.append_assoc,List.cons_append]
    exact ⟨_,⟨_,_,_,_,here _ _ _ _,rfl⟩,(body_before _ _ _).cut _⟩
  rw [List.append_assoc,List.cons_append]
  exact ⟨_,y.inside m _,List.prefix_refl _⟩

open R5Z.HistRun (Patch Write anchor area)

theorem written_from {t : Patch} (r : Write A b t) (s : Sound (A ++ [b]))
    (sealedOld : Sealed (A ++ [b]) t.before) (f : Formed t.before)
    (v : At (A ++ [b]).length t.new X) (ne : X ≠ Tree.empty) :
    From (anchor A.length t+1) (R5Z.PhysBT.body (anchor A.length t) t.rest) X := by
  have a := insertion s r.key.1 r.key.2.1 r.key.2.2
  obtain ⟨Y,tY,h⟩ := projected_from a (r.read.formed f) (r.read.closed s r.key.1 sealedOld) r.close v ne
  have m := tY.moveMany (w:=A.length+1) (by simp [receive]) t.kept.length
  rw [show (receive A b t.fee).length+t.kept.length = anchor A.length t+1 by simp [receive,R5Z.HistRun.anchor];omega] at m
  obtain ⟨Z,m',k⟩ := m.extend (G:=R5Z.PhysBT.body (anchor A.length t) t.rest) (R5Z.HistRun.read_prefix_body r)
  exact ⟨Z,m',h.trans k⟩
end R5ZFrontBTReturn
