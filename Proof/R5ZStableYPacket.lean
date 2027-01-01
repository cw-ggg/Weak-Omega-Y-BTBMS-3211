import R5ZStableYCount
import R5ZRaiseGridY
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZStableY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY R5ZRaiseGridY
open R5Z.Letter hiding Stop High
open R5Z.Letter.SupportY (owner)
open R5Z.Outer.Y (State initial delta advance star hidden)
variable {w u t h d pre v x r z : Word} {g : Zones} {ds es ys xs bs : Blocks} {m n j : ℕ} {s : Tree}

theorem skip_low (p : Point v) (a : owner pre (m+1) = some m) (k : Stop m r)
    (l : (lowOut m v).length + r.length ≤ n) : ∃ j, r.length ≤ j ∧
    (lowOut m v).length + mass (values (sweep false j (pre ++ lowOut m v) r)) =
      mass (values (sweep false n pre (lowOut m v ++ r))) := by
  obtain ⟨b,c,e⟩ := low_out p m
  rcases e with e|⟨t,e⟩
  · refine ⟨n,by simpa [e] using l,by simp [e]⟩
  rw [e,List.length_cons] at l
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [e] at b c
  obtain ⟨f,y⟩ := cut (m:=m) (v:=t) (fun _ h => b _ (.tail _ h)) k
  refine ⟨n,by omega,?_⟩
  rw [e,List.cons_append,sweep_cons,a]
  simp only [limit,Bool.false_eq_true,if_false,le_refl,if_true,layer,f,y,values_hole,c,mass_cons (m:=m),e]

theorem packet_cost (i : LettersOK ds) (p : Point v) (a : owner pre (leading m ds) = some m)
    (b : 4 ≤ m) (k : Stop m r) (l : (emit (.hole m ds v)).length + r.length ≤ n) :
    ∃ j, r.length ≤ j ∧ (emit (.hole m ds v)).length + mass (values (sweep false j
      (pre ++ emit (.hole m ds v)) r)) = weight ds +
      mass (values (sweep false n pre (emit (.hole m ds v) ++ r))) := by
  induction ds generalizing pre n with
  | nil => exact (skip_low p a k l).imp fun _ y => ⟨y.1,by rw [show weight [] = 0 from rfl,Nat.zero_add];exact y.2⟩
  | cons d ds ih =>
    obtain ⟨f,ii⟩ := List.forall_mem_cons.mp i
    obtain ⟨g,q,y,rfl⟩ := actual f false
    obtain ⟨_,e,c⟩ := f.1
    have hi : Above 4 (render g) := (List.cons.inj e).2.symm ▸ c
    let z := emit (.hole m ds v)
    let u := (4 :: render g).map (· + (m-2))
    have eq : emit (.hole m ((4::render g)::ds) v) = u ++ z := by
      rw [emit_add b,raw_cons,List.map_append,List.map_map]
      unfold z u;rw [emit_add b];congr 1;apply List.map_congr_left;intro x _;dsimp;omega
    change owner pre (m+2) = some m at a
    have o : owner (pre ++ u) (leading m ds) = some m := by
      have h : Above (m+1) u := by
        intro x mem;obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
        rcases List.mem_cons.mp h with rfl|h
        · omega
        have := hi _ h;omega
      cases ds with
      | nil => change owner (pre ++ u) (m+1) = _;rw [bypass h le_rfl];exact owner_lower a (by omega) (by omega)
      | cons =>
        have z : (u.reverse.find? (· < m+2)) = none := by
          apply List.find?_eq_none.mpr
          intro x hx;have := h _ (List.mem_reverse.mp hx);simp;omega
        change owner (pre ++ u) (m+2) = _
        rw [owner,List.reverse_append,List.find?_append,z];exact a
    have low : Stop (4+(m-2)) (z ++ r) := by
      have h : Stop (4+(m-2)) z := by
        unfold z;rw [emit_add b]
        have k := (raw_ok (ds:=ds) (fun _ j => (ii _ j).1) p).2.1
        generalize raw ds v = t at *
        cases t with
        | nil => simp [Stop]
        | cons x t => have := k x rfl;simp [Stop];omega
      exact stop_append h (fun _ j => (k _ j).trans (by omega))
    have ul : u.length = (render g).length + 1 := by simp [u]
    rw [eq,List.length_append,ul] at l
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨j,jl,seg⟩ := R5ZTreeSY.segment y hi (R5ZTreeSY.shadow pre le_rfl (m-2)) low
      (n:=n) (by rw [List.length_append];omega)
    rw [List.length_append] at jl
    obtain ⟨j',l',res⟩ := ih ii o jl
    have key : values (sweep false (n+1) pre (u ++ (z ++ r))) = values g ++
        values (sweep false j (pre ++ u) (z ++ r)) := by
      unfold u;rw [List.map_cons,List.cons_append,sweep_cons,show owner pre (4+(m-2)) = some m by rw [show 4+(m-2)=m+2 by omega,a]]
      simp only [if_neg (by change ¬ 4+(m-2) ≤ m+1;omega : ¬ 4+(m-2) ≤ limit false m),values_keep]
      simpa only [List.append_assoc,List.singleton_append] using seg
    refine ⟨j',l',?_⟩
    rw [eq,List.length_append,ul,List.append_assoc,← List.append_assoc pre,key,mass_append,
      weight_cons,visible_eq y,split y]
    unfold z at *;omega

def extra (g : Zones) := ((packets g).map (fun p => weight p.1)).sum

def Sound (g : Zones) := ∀ m ds v, Cell.hole m ds v ∈ g → LettersOK ds

theorem sound (i : Internal w) : Sound (atHead true w) := fun _ _ _ a _ m => (holes i _ _ _ a).2.2 _ m |>.1

theorem swept (a : Legal true pre g) (b : Sound g) (h : Above 6 (render g))
    (l : (render g).length ≤ n) : (render g).length = kept g + extra g +
      mass (values (sweep false n pre (render g))) := by
  induction a generalizing n with
  | nil => cases n <;> rfl
  | @keep pre g x m o k _ ih =>
    change m+2 < x at k
    rw [render_keep,List.length_cons] at l
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have r := ih (fun _ _ _ j => b _ _ _ (.tail _ j)) (fun _ j => h _ (.tail _ j)) (n:=n) (by omega)
    rw [render_keep,List.length_cons,sweep_cons,o]
    simp only [if_neg (by change ¬ x ≤ m+1;omega : ¬ x ≤ limit false m),values_keep]
    change _ = kept g + 1 + extra g + _;omega
  | @hole pre g m ds v f o k _ ih =>
    rw [render_hole,List.length_append] at l
    rw [render_hole,above_append] at h
    have y : 4 ≤ m := by
      obtain ⟨_,⟨t,e⟩,_⟩ := f.data
      have := h.1 _ (show leading m ds ∈ _ by rw [e];simp)
      have := lead_range m ds;omega
    obtain ⟨j,jl,q⟩ := packet_cost (b m ds v List.mem_cons_self) f.point o y k l
    have r := ih (fun _ _ _ j => b _ _ _ (.tail _ j)) h.2 jl
    rw [render_hole,List.length_append]
    change _ = kept g + (weight ds + extra g) + _;omega

theorem expense (a : RealHead w) : ∃ g, atHead true w = front g ∧ Legal true anchor g ∧
    w = 4 :: render g ∧ visible w = kept g + 1 + extra (atHead true w) := by
  obtain ⟨g,e,f,rfl⟩ := actual a.1 true
  obtain ⟨_,q,k⟩ := a.2
  have b := sound a.1;rw [e] at b
  have r := swept f (fun _ _ _ j => b _ _ _ (.tail _ (.tail _ (.tail _ j))))
    (show Above 6 (render g) from (List.cons.inj q).2.symm ▸ k) le_rfl
  refine ⟨g,e,f,rfl,?_⟩
  rw [visible,names,at_four,List.length_cons,e]
  change _ - mass (values (sweep false _ _ _)) = _ + extra g;omega

theorem extra_bound (a : (ds,v) ∈ packets g) : weight ds ≤ extra g := by
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f:=fun p : Packet => weight p.1) a)

theorem highRank (a : RealHead w) (k : h ∈ (book w).high) :
    RealHead h ∧ h < w ∧ visible h < visible w ∧ rank h < rank w := by
  obtain ⟨r,l,_⟩ := high_size a.1 k
  obtain ⟨t,m,j⟩ := List.mem_flatMap.mp (((directory a.1).1.high _).mp k)
  obtain ⟨⟨ds,v⟩,p,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,b⟩ := R5ZTreeY.member.mp p
  have z := (tree_bound (real_packet a.1 p).1 (sound a.1 _ _ _ b) j).trans (extra_bound p)
  obtain ⟨_,_,_,_,e⟩ := expense a
  exact ⟨r,l,by omega,rank_lt (by omega)⟩
end R5ZStableY
