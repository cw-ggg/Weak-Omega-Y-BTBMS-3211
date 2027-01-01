import R5ZBTAdmitRead
import R5ZSupportBTLeaves
set_option maxHeartbeats 1600000
namespace R5ZBTAdmit
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZPaste
open R5WReselectReview (Cut)
variable {A B d E : Forest} {a c o : ColAddr} {x y : Cut} {i j k n p q : ℕ} {u : Column}

variable {a b : Cut} {w u v : List Forest} {t : Forest}

/-- 纸稿的 σ 为真实最小原生许可，并不预设计算得到的支撑就是它。 -/
theorem minimum (p : Supplied d) : ∃! a : Cut, Least d a := by
  obtain ⟨_,_,_,h⟩ := supplied_iff.mp p;exact R5ZFan.least h

theorem eq_minimum (p : Supplied d) (h : Least d a) :
    Native (support d) ↔ support d = a.val.val := by
  refine ⟨fun n => ?_,fun e => ⟨a,e⟩⟩
  obtain ⟨b,⟨e,k⟩,_⟩ := least p n
  rw [(minimum p).unique k h] at e;exact e

theorem min_strong (h : Least d a) : Strong a.val.val := h.1.choose_spec.1

theorem min_strict (p : Supplied d) (h : Least d a) (m : t ∈ doubles a.val.val) : d < t := by
  obtain ⟨b,j⟩ := h.1
  have l := ((permit_iff j.1 p).mp ⟨b,j⟩).1 t m
  apply l.lt_of_ne;intro e;subst t
  obtain ⟨x,y,k,r,f⟩ := permits j.1 m
  exact (h.2 x y k).not_gt (r.trans_le f)

theorem min_full (p : Supplied d) (h : Least d a) :
    above d (letters a.val.val) = [] ∨ above d (letters a.val.val) = letters a.val.val := by
  have s := min_strong h
  rw [above]
  generalize u : letters a.val.val = w
  cases w with
  | nil => exact .inl rfl
  | cons t ts =>
    by_cases y : d < t
    · right
      have l : ∀ b ∈ ts, d < b := by
        rcases hat_or_doubles s u with ⟨_,_,v⟩|⟨v,_⟩
        · exact fun _ m => min_strict p h (v ▸ m)
        exact fun _ m => min_strict p h (by rw [v];exact .tail _ m)
      have z := List.takeWhile_append_of_pos (p:=fun a => decide (d < a)) (l₁:=t::ts) (l₂:=[])
        (fun _ m => decide_eq_true (List.forall_mem_cons.mpr ⟨y,l⟩ _ m))
      simpa using z
    left;rw [List.takeWhile_cons,if_neg (by simpa using y)]

theorem min_empty (p : Supplied d) (h : Least d a) (z : above d (letters a.val.val) = []) :
    support d = a.val.val ∧ strictSupport d = [] := by
  have s := min_strong h
  have top : ∀ t ∈ letters a.val.val, t ≤ d := by
    intro t m
    rw [above] at z
    have r := letters_order ((strong_raw _).mp s).1
    generalize letters a.val.val = w at z m r
    cases w with
    | nil => contradiction
    | cons b ts =>
      have k : b ≤ d := le_of_not_gt fun l => by
        rw [List.takeWhile_cons,if_pos (decide_eq_true l)] at z;contradiction
      rcases List.mem_cons.mp m with rfl|m
      · exact k
      exact ((List.pairwise_cons.mp r).1 t m).trans k
  have n : doubleRoot ∉ a.val.val.cols := by
    intro v
    have q : a.val.val.cols[cut a.val.val]? = some doubleRoot := List.getElem?_idxOf v
    have g := double_at q
    have u : block a.val.val (cut a.val.val) ∈ doubles a.val.val := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_map.mpr ⟨_,?_,rfl⟩,(R5ZFan.front g).mpr q⟩
      obtain ⟨_,y,j⟩ := clean_cols ((strong_raw _).mp s).1
      exact (sites_mem (i:=1) (E:=a.val.val) (by rw [List.drop_one]) (by rw [y];exact j)).mpr ⟨g.pos,g⟩
    apply (min_strict p h u).not_ge
    apply top
    rw [letters];split
    · generalize doubles a.val.val = ds at u ⊢
      cases ds with
      | nil => contradiction
      | cons => rw [prepend];split;exact .tail _ u;exact u
    exact u
  have l : lift a.val.val ≤ d := by
    by_cases l : 1 < cut a.val.val
    · obtain ⟨b,_,q,t⟩ := first_cap l
      rw [high_self n] at t
      exact t.trans (top _ (by rw [q];exact .head _))
    have t : high a.val.val = rootBT := by_contra fun k => l ((high_trivial s).mp k)
    rw [← high_self n,t];exact p.1.bottom
  obtain ⟨b,t⟩ := h.1
  have e := (support_of_start p.1 t n l).1
  exact ⟨e,by rw [strictSupport,e];exact z⟩

/-- 真实最小许可的严格截词与已供应词的原生前缀比较。 -/
theorem min_before (p : Supplied d) (h : Least d a) (g : Image w) (n : w ≠ [])
    (l : Desc (w ++ [d])) : above d (letters a.val.val) ≤ w ↔ support d ≤ joinLetters w := by
  obtain ⟨x,s,e⟩ := g
  have r := join_scan s.1;rw [e] at r
  rw [scan_letters ((strong_raw _).mp s.1).1] at e
  constructor
  · intro b
    rcases min_full p h with z|z
    · obtain ⟨k,t⟩ := min_empty p h z
      have i : Image w := ⟨x,s,by rw [scan_letters ((strong_raw _).mp s.1).1,e]⟩
      exact thresholds (nonempty_extend i n p ⟨a,k⟩ (pasting p) (by rw [t];exact le_of_not_gt (List.not_lt_nil _)) l) w d [] rfl n
    obtain ⟨y,m⟩ := h.1
    rw [z,← e] at b
    rw [r]
    exact (support_necessary p.1 m).trans (le_of_not_gt fun q => b.not_gt (letters_strict s.1 m.1 q))
  intro k
  have c : ∀ b ∈ doubles x.val.val, d ≤ b := fun _ m =>
    (List.pairwise_append.mp l).2.2 _ (e ▸ doubles_sub (x:=x) m) _ (.head _)
  obtain ⟨y,b⟩ := (permit_iff s.1 p).mpr ⟨c,k.trans_eq r⟩
  rw [← e];exact (le_of_not_gt (List.takeWhile_prefix _).le).trans
    (le_of_not_gt (fun q => (h.2 x y b).not_gt ((letters_rank s.1 (min_strong h)).mp q)))
end R5ZBTAdmit
