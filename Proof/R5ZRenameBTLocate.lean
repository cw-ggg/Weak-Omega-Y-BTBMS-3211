import R5ZRenameBTWeak

/-! 改用实际 Safe 与原生值表，沿 R5ZBTMaterialAttain 定位单裸的上界。 -/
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

variable {A : Forward} {j : ℕ}

theorem safe_next (h : Safe false A j (c::cs)) (e : port c = none) :
    Safe false (A ++ [some j]) (j+1) cs ∧ (∀ z ∈ c, Safe false (A ++ [some j]) (j+1) z.2.cols) := by
  cases h with
  | gap g => rw [trigger_false,e] at g;contradiction
  | keep _ _ a b => exact ⟨b,a⟩

theorem safe_skip (h : Safe false A j (bare p::cs)) :
    Safe false (R5ZZoneBTRun.skip A (bare p :: segment p cs).length) j (cs.dropWhile (stays p)) := by
  cases h with
  | gap g _ _ b => obtain rfl := Option.some.inj g;exact b
  | keep g => contradiction

theorem scan_bound (u : Standard d) (h : Safe false A j cs) (size : A.length = s.length+1)
    (mem : ∀ v ∈ scan (s.length+1) cs, v ∈ names d) (g : m ∈ visits n (.node cs))
    (w : (m.extend s).pays = true) (b : best d = (m.extend s).value) (a : m.current = bare p) :
    Bounded d := by
  induction cs using (measure mass).wf.induction generalizing s n m A j with
  | h cs ih =>
    rw [unfold_scan] at mem
    cases cs with
    | nil => exact (visit_nonempty g rfl).elim
    | cons c cs =>
      rw [R5ZBTZone.step] at mem
      cases e : port c with
      | some q =>
        rw [e] at mem;obtain rfl := port_iff.mp e
        rcases scan_gap u h size (mem _ (.head _)) g w b with x|⟨t,k,rfl⟩
        · exact x
        let ds := bare q :: segment q cs
        refine ih _ ?_ (s:=s ++ ds.map R5ZSupportBT.whole) (safe_skip h) ?_ ?_ k ?_ ?_ a
        · have v := rest_lt (bare q) cs
          have l := segment_mass q cs;change mass _ < mass _;omega
        · simp [R5ZZoneBTRun.skip,ds,size];omega
        · rw [List.length_append,List.length_map,show s.length+ds.length+1 =
            s.length+1+1+(segment q cs).length by simp [ds];omega]
          exact fun v m => mem v (.tail _ m)
        · simpa only [Mark.extend,List.append_assoc,List.map_singleton] using w
        simpa only [Mark.extend,List.append_assoc,List.map_singleton] using b
      | none =>
        rw [e] at mem
        cases n with
        | zero => contradiction
        | succ n =>
          obtain ⟨bs,d',t,r,k⟩ := visit_iff.mp g
          rw [Tree.cols] at r
          cases bs with
          | nil =>
            obtain ⟨rfl,rfl⟩ := List.cons.inj r
            rcases k with ⟨es,q,G,ts,j,f,z,rfl⟩|⟨_,rfl⟩
            · have mm : (q,G) ∈ c := by rw [f];simp
              refine ih (n:=n) (m:=j) _ (inner_lt mm cs) (s:=s ++ [active es q]) ((safe_next h e).2 _ mm) ?_ ?_ ?_ ?_ ?_ a
              · simp [size]
              · rw [List.length_append,List.length_singleton]
                exact fun v m => mem v (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,mm,m⟩))
              · cases G;exact z
              · simpa only [Mark.extend,List.append_assoc,List.map_nil,List.nil_append] using w
              simpa only [Mark.extend,List.append_assoc,List.map_nil,List.nil_append] using b
            have t := e.symm.trans (port_iff.mpr a);contradiction
          | cons x bs =>
            obtain ⟨rfl,k'⟩ := List.cons.inj r
            have t' : ∃ t ∈ visits (n+1) (.node cs), m = t.extend [whole c] := by
              rcases k with ⟨es,q,G,ts,j,f,z,rfl⟩|⟨ne,rfl⟩
              · exact ⟨j.extend (bs.map R5ZSupportBT.whole ++ [active es q]),visit_iff.mpr
                  ⟨_,_,_,k',.inl ⟨_,_,_,_,_,f,z,rfl⟩⟩,rfl⟩
              exact ⟨⟨bs.map R5ZSupportBT.whole,d',.node t⟩,visit_iff.mpr ⟨_,_,_,k',.inr ⟨ne,rfl⟩⟩,rfl⟩
            obtain ⟨t',l,rfl⟩ := t'
            refine ih _ (rest_lt c cs) (s:=s ++ [whole c]) (safe_next h e).1 ?_ ?_ l ?_ ?_ a
            · simp [size]
            · rw [List.length_append,List.length_singleton]
              exact fun v m => mem v (List.mem_append_right _ m)
            · simpa only [Mark.extend,List.append_assoc,List.map_singleton] using w
            simpa only [Mark.extend,List.append_assoc,List.map_singleton] using b

theorem weak_bound (u : Standard d) (h : R5ZZoneBTRun.Regular d) (g : m ∈ visits (mu d+1) d)
    (w : m.pays = true) (b : best d = m.value) (a : m.current = bare p) : Bounded d := by
  have k : Tree.node d.cols = d := by cases d;rfl
  apply scan_bound (s:=[]) (m:=m) (cs:=d.cols) (n:=mu d+1) u h rfl _ _ w b a
  · rw [names,unfold_scan 0];exact fun _ h => h
  rw [k];exact g

theorem dichotomy (u : Standard d) (h : R5ZZoneBTRun.Regular d) (p : DoubleBlock d) (l : Local d) :
    Bounded d ∨ best d = primary d := by
  obtain ⟨x,e,s⟩ := R5ZBTAdmit.root_exists
  rcases best_cases d with z|⟨m,t,w,y⟩
  · exact .inl ⟨x,(z.trans e.symm).le⟩
  rcases strong_bound p s l e t w with ⟨a,r⟩|k
  · exact .inl (weak_bound u h t w y r)
  exact .inr ((y.trans_le k).antisymm (best_primary p))
end R5ZRenameBT
