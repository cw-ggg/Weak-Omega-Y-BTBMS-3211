import R5ZRenameBTStrong

/-! 改用实际 Safe 与原生值表，沿 R5ZBTMaterialWeak 定位单裸的上界。 -/
set_option maxHeartbeats 1800000
namespace R5ZRenameBT
open R5ZBTMaterial
open R5ZZoneBTRun (Forward Safe trigger_false)
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

open R5TriProbe (R)
open R5Global.Ordinary (Clean)
variable {r p i n : ℕ} {s t : Stack} {c a : Column} {F E d : Forest} {m : Mark} {v : Visible}
  {bs cs ds es ts : List Column} {x y b : Cut}

def Bounded (d : Forest) := ∃ z : Cut, best d ≤ z.val.val

variable {A : Forward} {j : ℕ}

theorem safe_past (h : Safe false A j (bare p :: cs)) (e : A.length = s.length+1) :
    p < s.length+1 ∧ paintAll (s.length+1) p (value (s.length+1) p cs).cols = bare p :: segment p cs := by
  rw [← e]
  cases h with
  | gap g l r => obtain rfl := Option.some.inj g;exact ⟨l.lt,r⟩
  | keep g => contradiction

theorem piece_upper (pre : paintAll r p x.val.val.cols = bs ++ bare p :: cs)
    (l : p < r) (w : best d = material (r+bs.length) (.node (cs ++ ts)))
    (exit : ts = [] ∨ ∃ c ys, ts = c::ys ∧ stays p c = false) : Bounded d := by
  obtain ⟨a,k,_,t,e,f⟩ := component l pre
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
  obtain ⟨_,b'⟩ := piece_bounds k low
  obtain ⟨z,g⟩ := R5ZBTAdmit.extra_native k
  exact ⟨z,(w.trans_le b').trans_eq g⟩

theorem scan_gap (u : Standard d) (h : Safe false A j (bare p :: cs))
    (size : A.length = s.length+1)
    (mem : value (s.length+1) p cs ∈ names d) (g : m ∈ visits n (.node (bare p :: cs)))
    (w : (m.extend s).pays = true) (b : best d = (m.extend s).value) :
    Bounded d ∨ ∃ a ∈ visits n (.node (cs.dropWhile (stays p))),
      m = a.extend ((bare p :: segment p cs).map R5ZSupportBT.whole) := by
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨l,f⟩ := safe_past h size
    obtain ⟨x,r⟩ := u _ mem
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
      left;apply piece_upper f l b
      cases g : ds with
      | nil => exact .inl rfl
      | cons a es =>
        right;refine ⟨a,es,rfl,?_⟩
        have t := List.head?_dropWhile_not (p:=stays p) (l:=cs)
        rw [show cs.dropWhile (stays p) = _ from g] at t;exact t
end R5ZRenameBT
