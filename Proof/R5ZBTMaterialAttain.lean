import R5ZBTMaterialWeak

/-! 沿真实扫描找出给出最大材料的单裸所属的最外片。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

variable {r p i n : ℕ} {s : Stack} {c : Column} {F E d : Forest} {m : Mark}
  {bs cs ds : List Column} {x y : Cut}

theorem scan_reached (u : Supplied d) (h : Context d s cs)
    (mem : ∀ v ∈ scan (s.length+1) cs, v ∈ names d) (g : m ∈ visits n (.node cs))
    (w : (m.extend s).pays = true) (b : best d = (m.extend s).value) (a : m.current = bare p) :
    Reached d := by
  induction cs using (measure mass).wf.induction generalizing s n m with
  | h cs ih =>
    rw [unfold_scan] at mem
    cases cs with
    | nil => exact (visit_nonempty g rfl).elim
    | cons c cs =>
      rw [R5ZBTZone.step] at mem
      cases e : port c with
      | some q =>
        rw [e] at mem;obtain rfl := port_iff.mp e
        rcases zone_scan u h (mem _ (.head _)) g w b with x|⟨t,k,rfl⟩
        · exact x
        let ds := bare q :: segment q cs
        have eq : ds ++ cs.dropWhile (stays q) = bare q :: cs := by
          rw [List.cons_append,segment,List.takeWhile_append_dropWhile]
        rw [← eq] at h
        refine ih _ ?_ h.tail ?_ k ?_ ?_ a
        · have v := rest_lt (bare q) cs
          have l := segment_mass q cs;change mass _ < mass _;omega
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
              refine ih (n:=n) (m:=j) _ (inner_lt mm cs) (h.inner f) ?_ ?_ ?_ ?_ a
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
            refine ih _ (rest_lt c cs) (Context.tail (ds:=[c]) h) ?_ l ?_ ?_ a
            · rw [List.length_append,List.length_map,List.length_singleton]
              exact fun v m => mem v (List.mem_append_right _ m)
            · simpa only [Mark.extend,List.append_assoc,List.map_singleton] using w
            simpa only [Mark.extend,List.append_assoc,List.map_singleton] using b

theorem weak_reached (u : Supplied d) (g : m ∈ visits (mu d+1) d)
    (w : m.pays = true) (b : best d = m.value) (a : m.current = bare p) : Reached d := by
  have k : Tree.node d.cols = d := by cases d;rfl
  apply scan_reached (s:=[]) (m:=m) (cs:=d.cols) (n:=mu d+1) u _ _ _ w b a
  · intro i m r;rw [k] at r;exact fuel_enough (Nat.lt_succ_self _) r
  · rw [names,unfold_scan 0];exact fun _ h => h
  rw [k];exact g
end R5ZBTMaterial
