import R5ZRaisedBTSize
/-! 全紧凑长度和重新取帽是否改变字母给出一类可检验的下降条件。 -/
set_option maxHeartbeats 1900000
namespace R5ZRaisedBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZTreeBT (head low tree book)
open R5Z.Cantor (Named)
open R5WReselectReview (Cut)
variable {d e h y : Forest} {x : Cut} {b : Book}

theorem primary_mass (v : DoubleBlock d) : mu (primary d) + 1 ≤ mu d := by
  obtain ⟨cs,f⟩ := v.start
  have a : mu (removeBase 1 (.node cs)) ≤ mass cs := by
    rw [mass,mu_eq_length_gword,word_remove,shrink,List.length_map,List.length_take,mu_eq_length_gword];omega
  rw [primary,material,rooted,f,List.tail_cons,← mass,cons_mass,show mass [[]] = 1 from rfl,
    ← mu_cols d,f,← mass,cons_mass,show mass [doubleRoot] = 2 from rfl]
  rw [mass,mu_cols];omega

theorem head_tie (t : mu (head d) = mu d) : head d = d := by
  have k := mu_app (head d).cols (low d)
  rw [R5ZTreeBT.split,mu_cols,mu_cols] at k
  have l : low d = [] := by
    by_contra h
    have := mu_pos_E2 (F:=.node (low d)) h;omega
  have z := R5ZTreeBT.split d;rw [l,List.append_nil] at z
  exact (R5ZPaste.node_cols _).symm.trans ((congrArg Tree.node z).trans (R5ZPaste.node_cols _))

theorem tie (v : Strong x.val.val) (k : e ∈ scanLetters x.val.val) (t : mu x.val.val < mu e) :
    scanLetters x.val.val = [e] ∧ e = lift x.val.val ∧ doubleRoot ∉ x.val.val.cols := by
  rw [scan_letters ((strong_raw _).mp v).1] at k ⊢
  have no : e ∉ doubles x.val.val := by
    intro m;obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
    apply t.not_ge;apply (trim_mass _).trans
    rw [normalTail,rebase,mu_map];exact tail_mass _ _
  rw [letters] at k ⊢
  split at k
  case isFalse => contradiction
  next l =>
    obtain rfl := (prepend_mem k).resolve_right no
    have m : mu (lift (high x.val.val)) ≤ mu (high x.val.val)+1 := by
      have g := high_spec v
      obtain ⟨j,f,_,_,a⟩ := g
      have w : 1 < cut j.val.val := by
        rw [cut,List.idxOf_eq_length_iff.mpr a,← f,cut_len];exact l
      have u := hat_mass w;rw [high_self a] at u;rw [f];exact u
    have g := mu_app (x.val.val.cols.take (cut x.val.val)) (x.val.val.cols.drop (cut x.val.val))
    rw [List.take_append_drop,mu_cols] at g
    have z : x.val.val.cols.drop (cut x.val.val) = [] := by
      by_contra h;have := mu_pos_E2 (F:=.node (x.val.val.cols.drop (cut x.val.val))) h
      unfold high at m t;omega
    have f : high x.val.val = x.val.val := by
      have k := List.take_append_drop (cut x.val.val) x.val.val.cols
      rw [z,List.append_nil] at k;rw [high,k,R5ZPaste.node_cols]
    have b := (cut_spec x.val.val).1;rw [f] at b
    rw [if_pos l,cut_doubles v,z,f];exact ⟨rfl,rfl,b⟩

def bit (d : Forest) : ℕ := if lift (primary d) = d then 0 else 1

def weight (d : Forest) := 2*mu d + bit d

theorem drop_weight (a : mu e < mu d) : weight e < weight d := by
  unfold weight bit;split_ifs <;> omega

theorem high_drop (u : Supplied d) (m : h ∈ (book d).high) : weight h < weight d :=
  drop_weight (by have := high_mass u m;omega)

def Budget (d y : Forest) := mu y + 1 < mu d ∨
  (mu y + 1 ≤ mu d ∧ (doubleRoot ∈ y.cols ∨ y = primary d ∨ bit d = 1))

theorem primary_budget (v : DoubleBlock d) : Budget d (primary d) :=
  .inr ⟨primary_mass v,.inr (.inl rfl)⟩

theorem upper_drop (r : Raised b d y) (u : RealHead d) (a : Interior y) (l : Budget d y)
    (f : scanLetters y ≠ [d]) (k : e ∈ scanLetters y) (m : h ∈ Named.heads (tree e)) : weight h < weight d := by
  obtain ⟨x,rfl⟩ := R5ZPaste.check_iff.mp (local_iff.mp (r.local_iff.mpr a))
  have s := (r.strong u).1
  have g := supplied s (d:=e) (by rw [← scan_letters ((strong_raw _).mp s).1];exact k)
  have p := spell_mass (.inr k)
  obtain ⟨q,b⟩ := tree_mass g m
  by_cases j : mu h < mu d
  · exact drop_weight j
  rcases l with l|⟨l,o⟩
  · omega
  obtain ⟨t,c,z⟩ := tie s k (by omega)
  have ne : e ≠ d := fun e => f (by rw [t,e])
  have eq : h = e := b.resolve_right (by omega) |>.trans (head_tie (by rw [← b.resolve_right (by omega)];omega))
  have one : bit d = 1 := by
    rcases o with o|o|o
    · contradiction
    · rw [bit,← o,← c,if_neg ne]
    exact o
  have zero : bit e = 0 := by rw [bit,c,primary_lift (head_empty ((strong_raw _).mp s).1),if_pos rfl]
  rw [eq,weight,weight,one,zero];omega
end R5ZRaisedBT
