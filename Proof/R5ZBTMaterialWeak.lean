import R5ZBTMaterialPieces

/-! 片首至退出位置之间的付回若取到最大材料，则整片达到支撑。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

open R5TriProbe (R)
open R5Global.Ordinary (Clean)
variable {r p i n : ℕ} {s t : Stack} {c a : Column} {F E d : Forest} {m : Mark} {v : Visible}
  {bs cs ds es ts : List Column} {x y b : Cut}

theorem bare_past (h : Admission x y d) (a : (Mark.mk s (bare p) (.node cs)) ∈ visits (mu d+1) d) :
    p < s.length+1 ∧ paintAll (s.length+1) p (value (s.length+1) p cs).cols = bare p :: segment p cs := by
  let b := x.val.val.cols.length-1
  have w : x.val.val.cols.length = 1+b := by
    have l := width_pos (R5Global.Ordinary.positive ((strong_raw _).mp h.1).1)
    unfold b;omega
  have ad : y.val.val.cols = x.val.val.cols ++ (d.map (raised b)).cols := by rw [h.2.2];rfl
  obtain ⟨z,_,n,_,t,_⟩ := locate (π:=[]) (E:=y.val.val) rfl (visit_prepend ad (move_visit (raised b) a))
  simp only [Mark.extend,Mark.map,List.length_append,List.length_map,level,List.map_nil,List.sum_nil,
    Nat.zero_add,w] at n t
  have l := (detached y.val.property (p:=raised b p) t).1
  rw [n] at l
  refine ⟨by unfold raised shiftVal at l;split at l <;> omega,?_⟩
  let U := unport p cs
  have g : Tree.map (push (s.length+1)) (U.map (·-(s.length+1))) = U := by
    rw [treeMap_map];exact local_fix h a (by intro i l;simp [push,shiftVal,Nat.sub_add_cancel l])
  have eq := congrArg Tree.cols g
  rw [ker_map_cols] at eq
  rw [value_eq,rooted,Tree.cols,paintAll,List.map_cons,paint_nil]
  congr 1
  change (U.map (·-(s.length+1))).cols.map ((R5Series.Figure.Gate.fill p) ∘ Tree.mapCol (push (s.length+1))) = _
  rw [← List.map_map,eq];exact paint_back p _

theorem zone_reached (u : Supplied d) (pre : paintAll r p x.val.val.cols = bs ++ bare p :: cs)
    (l : p < r) (mem : x.val.val ∈ names d) (w : best d = material (r+bs.length) (.node (cs ++ ts)))
    (exit : ts = [] ∨ ∃ c ys, ts = c::ys ∧ stays p c = false) : Reached d := by
  obtain ⟨a,k,v,t,e,f⟩ := component l pre
  rw [e,List.append_assoc] at w
  have low : t ++ ts = [] ∨ ∃ c ds, t ++ ts = c::ds ∧ stays (r+bs.length) c = false := by
    rcases f with rfl|⟨z,rfl⟩
    · rw [List.nil_append]
      rcases exit with rfl|⟨c,ds,rfl,h⟩
      · exact .inl rfl
      refine .inr ⟨c,ds,rfl,?_⟩
      cases c with
      | nil => rfl
      | cons e =>
        change decide (p ≤ e.1) = false at h
        exact decide_eq_false (show ¬ r+bs.length ≤ e.1 by simp at h;omega)
    exact .inr ⟨bare p,_,rfl,decide_eq_false (by omega : ¬ r+bs.length ≤ p)⟩
  obtain ⟨a',b'⟩ := piece_bounds k low
  obtain ⟨db,_,_,h⟩ := R5ZPaste.supplied_iff.mp u
  have p' := prefix_sandwich k (a'.trans_eq w.symm) (w.trans_le b') (support_min db h).1 u.strong
  have p'' : support d ≤ a.val.val := by
    have id (v : Forest) : Tree.node v.cols = v := by cases v;rfl
    rw [← id (support d),← id a.val.val,board_le];exact le_of_not_gt (p'.map tokens).le
  exact .inr ⟨_,mem,p''.trans (le_of_not_gt (fun q => v.not_gt ((R5TriProbe.compare _ _).mpr q)))⟩

theorem zone_scan (u : Supplied d) (h : Context d s (bare p :: cs))
    (mem : value (s.length+1) p cs ∈ names d) (g : m ∈ visits n (.node (bare p :: cs)))
    (w : (m.extend s).pays = true) (b : best d = (m.extend s).value) :
    Reached d ∨ ∃ a ∈ visits n (.node (cs.dropWhile (stays p))),
      m = a.extend ((bare p :: segment p cs).map R5ZSupportBT.whole) := by
  cases n with
  | zero => contradiction
  | succ n =>
    have ne : cs ≠ [] := by
      intro e;subst cs
      obtain ⟨bs,c,t,q,l⟩ := visit_iff.mp g
      cases bs with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj q
        obtain ⟨es,i,G,t',a,e,j,_⟩ := l.resolve_right (by simp)
        have m' : (i,G) ∈ bare p := by rw [e];simp
        exact visit_nonempty j (Prod.mk.inj (List.mem_singleton.mp m')).2
      | cons => simp [Tree.cols] at q
    have site : Mark.mk s (bare p) (.node cs) ∈ visits (mu d+1) d := by
      have l := h 1 _ (visit_iff.mpr ⟨[],_,_,rfl,.inr ⟨ne,rfl⟩⟩)
      simpa only [Mark.extend,List.map_nil,List.append_nil] using l
    obtain ⟨_,_,_,adm⟩ := R5ZPaste.supplied_iff.mp u
    obtain ⟨l,f⟩ := bare_past adm site
    obtain ⟨x,r⟩ := standard u _ mem
    rw [r] at mem f
    obtain ⟨bs,c,t,q,k⟩ := visit_iff.mp g
    let ds := cs.dropWhile (stays p)
    have eq : (bare p :: segment p cs) ++ ds = bs ++ c::t := by
      rw [List.cons_append,segment,List.takeWhile_append_dropWhile];exact q
    rcases List.append_eq_append_iff.mp eq with ⟨es,e,z⟩|⟨es,e,z⟩
    · right;subst bs
      rcases k with ⟨a,i,G,ts,j,v,y,rfl⟩|⟨ne',rfl⟩
      · exact ⟨j.extend (es.map R5ZSupportBT.whole ++ [active a i]),visit_iff.mpr
          ⟨es,_,_,z,.inl ⟨_,_,_,_,_,v,y,rfl⟩⟩,by simp [Mark.extend,List.append_assoc]⟩
      exact ⟨⟨es.map R5ZSupportBT.whole,c,.node t⟩,visit_iff.mpr ⟨es,_,_,z,.inr ⟨ne',rfl⟩⟩,
        by simp [Mark.extend]⟩
    cases es with
    | nil =>
      rw [List.append_nil] at e;rw [e]
      right
      rcases k with ⟨a,i,G,ts,j,v,y,rfl⟩|⟨ne',rfl⟩
      · exact ⟨j.extend [active a i],visit_iff.mpr ⟨[],_,_,z.symm,.inl ⟨_,_,_,_,_,v,y,rfl⟩⟩,by simp [Mark.extend,List.append_assoc]⟩
      exact ⟨⟨[],c,.node t⟩,visit_iff.mpr ⟨[],_,_,z.symm,.inr ⟨ne',rfl⟩⟩,by simp [Mark.extend]⟩
    | cons a es =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj z
      rw [e] at f
      obtain ⟨rfl,rfl⟩ := on_zone f k w
      rw [Mark.value,Mark.extend,List.length_append,List.length_map,show s.length+bs.length+1 =
        s.length+1+bs.length by omega] at b
      left;apply zone_reached u f l mem b
      cases g : ds with
      | nil => exact .inl rfl
      | cons a es =>
        right;refine ⟨a,es,rfl,?_⟩
        have t := List.head?_dropWhile_not (p:=stays p) (l:=cs)
        rw [show cs.dropWhile (stays p) = _ from g] at t;exact t
end R5ZBTMaterial
