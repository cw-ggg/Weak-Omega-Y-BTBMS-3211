import R5ZFrontBTReturnHistory
import R5ZHistRunSchedule

/-! 复原未动后缀，逐次消去实际 execute 的写入。 -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace R5ZFrontBTReturn
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
open R5Z.HistRun (Patch Write Fit Host Current Check exec execute finalBody fit_append fit_cons fit_shift unpack)
variable {n z w i p q u : ℕ} {A B P R T U : Stack} {a b c l : Column} {F G H X J K V : Forest}

theorem At.prepend (v : At (z+P.length) F X) : At z (forest (P ++ F.cols)) X := by
  rw [←unpack F] at v
  rcases v.split with ⟨B,u,p,T,r,rfl⟩|⟨B,a,T,p,G,r,m,y⟩
  · rw [r,←List.append_assoc]
    exact ⟨_,_,_,_,here _ _ _ _,by rw [List.length_append,Nat.add_assoc]⟩
  rw [r,←List.append_assoc]
  apply At.inside m
  rw [List.length_append,←Nat.add_assoc];exact y

theorem At.undo (l : w ≤ z) (f : Formed F) (v : At (z+n) (shift w n F) X) : At z F X := by
  induction f generalizing z with
  | @node R _ _ ih =>
    rw [R5Z.Phys.shift_cols] at v
    rcases v.split with ⟨B,u,p,T,r,rfl⟩|⟨B,a,T,p,G,r,m,y⟩
    · obtain ⟨P,b,U,rfl,rfl,k,rfl⟩ := split_map r
      obtain ⟨i,q,rfl⟩ := unmove_duo k.symm
      refine ⟨_,_,_,_,here _ _ _ _,?_⟩
      rw [List.length_map,Nat.add_right_comm,body_move n (by omega),insert (by omega)]
    obtain ⟨P,b,U,eq,rfl,rfl,rfl⟩ := split_map r
    rw [move,mapCol_eq_map] at m
    obtain ⟨⟨i,W⟩,slot,j⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj j
    rw [eq]
    refine At.inside slot (ih b (by rw [eq];simp) _ slot (by omega) ?_) _
    rw [List.length_map,show z+n+P.length+1=z+P.length+1+n by omega] at y
    exact y

theorem location (e : P ++ R = B ++ a::T) :
    (∃ U, B = P ++ U ∧ R = U ++ a::T) ∨ ∃ U, P = B ++ a::U ∧ T = U ++ R := by
  rcases List.append_eq_append_iff.mp e with h|⟨U,rfl,t⟩
  · exact .inl h
  cases U with
  | nil => exact .inl ⟨[],by simp,t.symm⟩
  | cons b U =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj t
    exact .inr ⟨_,rfl,rfl⟩

theorem sibling (f : Fit z F) (i : z ≤ n) (d : ℕ) (P : Stack) :
    R5Z.PhysBT.body n (P ++ (shift z d F).cols) = R5Z.PhysBT.body n P := by
  have e : (shift z d F).cols.takeWhile (below n) = [] := by
    rw [R5Z.PhysBT.shift_cols]
    rw [← unpack F] at f
    cases g : F.cols with
    | nil => rfl
    | cons a R =>
      rw [g] at f
      have k := (fit_cons.mp f).1.ear
      cases a with
      | nil => rfl
      | cons a c =>
        have t := k a (.head _)
        have h : below n (move z d (a::c)) = false := by
          change decide (n ≤ shiftVal z d a.1) = false
          rw [shiftVal,if_neg t.not_ge];exact decide_eq_false (t.trans_le i).not_ge
        rw [List.map_cons,List.takeWhile_cons,if_neg (by rw [h];decide)]
  unfold R5Z.PhysBT.body
  rw [List.takeWhile_append];split
  · rename_i h;rw [e,List.append_nil,(List.takeWhile_prefix _).eq_of_length h]
  rfl

theorem At.separate (f : Fit z F) (v : At z (forest (P ++ (shift z P.length F).cols)) X) :
    At z (forest P) X ∨ At z F X := by
  rcases v.split with ⟨B,u,p,T,r,rfl⟩|⟨B,a,T,p,G,r,m,y⟩
  · rcases location r with ⟨U,rfl,e⟩|⟨U,h,rfl⟩
    · right;apply At.undo (w:=z) le_rfl f.1 (n:=P.length)
      rw [←unpack (shift _ _ _),e,List.length_append,←Nat.add_assoc]
      exact ⟨_,_,_,_,here _ _ _ _,rfl⟩
    left;rw [sibling f (by omega),h];exact ⟨_,_,_,_,here _ _ _ _,rfl⟩
  rcases location r with ⟨U,rfl,e⟩|⟨U,h,rfl⟩
  · right;apply At.undo (w:=z) le_rfl f.1 (n:=P.length)
    rw [←unpack (shift _ _ _),e]
    rw [List.length_append,←Nat.add_assoc] at y;exact y.inside m _
  left;rw [h];exact y.inside m _

theorem From.prepend (v : From (z+P.length) F X) : From z (forest (P ++ F.cols)) X := by
  obtain ⟨Y,a,b⟩ := v;exact ⟨_,a.prepend,b⟩

theorem write_from {t : Patch} (r : Write A b t) (s : Sound (A ++ [b]))
    (d : Current A b t.before) (v : At (A.length+1) (t.result A.length) X) (ne : X ≠ Tree.empty) :
    From (A.length+1) t.before X := by
  have f := d.fit
  rw [←unpack t.before,r.tail,fit_append,unpack,fit_shift le_rfl] at f
  rcases At.separate f.2 v with y|y
  · rw [unpack,show A.length+1=(A ++ [b]).length by simp] at y
    obtain ⟨Y,h,k⟩ := written_from r s d.closed d.fit.1 y ne
    obtain ⟨Z,m,j⟩ := h.extend (G:=forest t.rest) (List.takeWhile_prefix _)
    rw [←unpack t.before,r.read.layout,←List.singleton_append,←List.append_assoc]
    have z : A.length+1+(t.kept ++ [crown A.length b t.fee t.kept]).length =
        R5Z.HistRun.anchor A.length t+1 := by simp [R5Z.HistRun.anchor,Nat.add_assoc]
    rw [←z] at m
    exact ⟨Z,m.prepend,k.trans j⟩
  rw [←unpack t.before,r.tail]
  exact ⟨_,(y.moveMany le_rfl (t.cut A.length b).length).prepend,List.prefix_refl _⟩

def Contains (z : ℕ) (F G : Forest) := ∀ X, At z F X → X ≠ Tree.empty → From z G X

theorem Contains.trans (p : Contains z F G) (q : Contains z G H) : Contains z F H := by
  intro X a ne
  obtain ⟨Y,b,h⟩ := p X a ne
  obtain ⟨Z,c,k⟩ := q Y b (fun e => ne (le_antisymm (h.le.trans_eq e) (empty_le_D3 _)))
  exact ⟨_,c,h.trans k⟩

theorem exec_from {M : R5Z.HistRun.Menu} {L : List Patch} (s : Host A b) (d : Current A b F)
    (e : exec A b M F = some L) (check : ∀ t ∈ L, Check A b t) :
    Contains (A.length+1) (finalBody A.length F L) F := by
  induction M generalizing F L with
  | nil =>
    obtain rfl := (Option.some.inj e).symm
    exact fun _ v _ => ⟨_,v,List.prefix_refl _⟩
  | cons y M ih =>
    rcases R5Z.HistRun.exec_cons e with ⟨_,h⟩|⟨t,T,rfl,k,h⟩
    · exact ih d h check
    obtain ⟨rfl,_,r⟩ := R5Z.HistRun.tick_write k
    have next := (r.step s d (check _ (.head _))).2.1
    exact (ih next h (fun _ m => check _ (.tail _ m))).trans (fun _ => write_from r s.sound d)

theorem execute_from {L : List Patch} (s : Host A b) (d : Current A b F)
    (e : execute A b F = some L) (check : ∀ t ∈ L, Check A b t) :
    Contains (A.length+1) (finalBody A.length F L) F := exec_from s d e check
end R5ZFrontBTReturn
