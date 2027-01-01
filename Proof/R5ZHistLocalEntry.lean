import R5ZHistLocalRestore
/-! 非标准入口只在原表查公用水平列的高额返回和本根的严格穿越低额。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

def Under (A : Stack) (b : Column) (D : Forest) := ∀ B c H i, Place (A ++ [b]).length D B c H →
    Exit (A ++ [b] ++ B) c i A.length → due (priceRow (A ++ [b] ++ B).length c) i ≤ two →
    ∀ p, PhysBT.parent (priceRow (A ++ [b] ++ B).length c) 0 = some p → p < (A ++ [b] ++ B).length →
    Through (A ++ [b] ++ B) A.length (due (priceRow (A ++ [b] ++ B).length c) i) p →
    H ≤ shift A.length ((A ++ [b] ++ B).length-A.length) D

theorem selected_through (len : A.length = y+1) (edge : x < y) (t : Within y V) (ord : Rows (y+1) V)
    (v : Place (y+1) V B c F) (h : Sound (A ++ B ++ [c]))
    (e : Over (PhysBT.read A y) x Q) : ∃ p, PhysBT.parent (priceRow (A ++ B).length c) 0 = some p ∧
    p < (A ++ B).length ∧ Through (A ++ B) x Q p := by
  obtain ⟨p,g,big⟩ := t _ _ _ v
  rw [← len,← List.length_append] at g
  have l : p < (A ++ B).length := by
    obtain ⟨r,m,rfl⟩ := Option.map_eq_some_iff.mp g
    obtain ⟨a,k,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? m)
    rw [List.length_append,len];exact (ord _ _ _ v).1 _ k
  refine ⟨_,g,l,through_crown big l (sound_prefix h (List.prefix_append _ _)) edge ?_ ?_⟩
  · rw [PhysBT.read,List.getElem?_append_left (show y < A.length by omega)];exact e
  intro z a k
  rw [← len] at v
  obtain ⟨P,b,H,m,r,d⟩ := slot_place v (by omega : A.length ≤ z) k.le
  rw [List.getElem?_append_left k] at d
  rw [PhysBT.read,d,Option.getD_some,r,len];exact t _ _ _ (len ▸ m)

theorem first_before {M : Log} (h : Host A b) (o : Current A b t.before) (w : Write A b t) (eq : t.before = D)
    (steps : Undoes A.length D M) (er : ∀ e ∈ M, Early A.length e.1)
    (fr : Framed (HistRun.anchor A.length t+1) (area A.length t)) (n : Fit (A.length+1) t.new)
    (high : Margin A b D) (low : Under A b D) : Before A b D M t := by
  intro U c F i v e l
  have f := w.key.1
  have sel := w.read.selection
  rw [eq] at sel
  obtain ⟨H,j,le⟩ := selected_place sel v
  have gap := push_exit h.sound f t.kept e
  rw [shiftVal,if_neg (by omega)] at gap
  have small := push_due f t.kept l
  let R := U.map (move (A.length+1) t.kept.length)
  let d := move (A.length+1) t.kept.length c
  have z : A ++ [b] ++ (t.kept ++ [crown A.length b t.fee t.kept] ++ R) = aboard A b t ++ R := by
    simp [aboard,installed]
  have aim : H ≤ shift A.length ((aboard A b t ++ R).length-A.length) D := by
    rcases lt_or_ge two (due (priceRow (aboard A b t ++ R).length d) i) with hi|lo
    · have y := high _ _ _ i j
      rw [z] at y
      have pay := (w.pull h.ear h.sorted o.fit.1 o.fit.2 n.2).before
      exact y ⟨gap,hi,fun _ m => small.trans (gate_clear o.cap pay w.read.openGate.1 _ m)⟩
    have y := low _ _ _ i j
    have sound := column_sound h.sound (by simpa [← eq] using o.fit.2) j
    rw [z] at y sound
    have pi := place_space v t.kept
    have len := anchor_len A b t
    change Place (aboard A b t).length _ _ _ _ at pi
    rw [len] at pi
    obtain ⟨p,m,a,k⟩ := selected_through len (by unfold HistRun.anchor;omega) (actual_within w o.fit fr)
      (w.area_fit o.fit).2 pi sound (crown_over f w.key.2.1 small)
    exact y gap lo p m a k
  exact strip_space h.sound f le_rfl er (le.trans (aim.trans (shift_le_shift_D3 _ _ (steps.bound _))))

theorem restore_local (h : Start A b D) (e : Entrance A b D) (r : Ranked (A.length+1) D.cols)
    (s : Store A b D) (old : Margins A (b::D.cols)) (low : Under A b D)
    (run : execute A b D = some L) :
    Finished A b D L ∧ ∀ t ∈ L, Returns A b D (log A.length L) t.new := by
  have p := physical h e r s run
  obtain ⟨top,more⟩ := margins_cons.mp old
  rw [unpack] at top
  refine ⟨p.finished,restore h.host p run more ?_⟩
  intro t T y
  have m : t ∈ L := by rw [y];exact List.mem_cons_self
  obtain ⟨w,o,n,_⟩ := p.finished.trace.each _ m
  have own := (all_margins h.host p run more _ m).1
  rw [y] at run
  have v := p.finished.trace.moves
  exact settle_margin h.host p.finished m (p.each _ m).2.1
    (first_before h.host o w (first run) v.undo v.early (p.each _ m).2.2.2.2 n (top h.host.active) low) own

theorem native_opening (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b) :
    Margins A (b::(Phys.body E o).cols) ∧ Under A b (Phys.body E o) := by
  have ret : ∀ B c H i, Place (A ++ [b]).length (Phys.body E o) B c H →
      Exit (A ++ [b] ++ B) c i A.length → H ≤ shift A.length ((A ++ [b] ++ B).length-A.length) (Phys.body E o) := by
    intro B c H i v e
    obtain ⟨y,t,g,r,l⟩ := actual_place st get (List.prefix_refl _) v
    exact l.trans (exits std t g r e).le
  rw [margins_cons,unpack]
  exact ⟨⟨fun _ _ _ _ _ v e => ret _ _ _ _ v e.1,native_margins std st get⟩,fun _ _ _ _ v e _ _ _ _ _ => ret _ _ _ _ v e⟩

end R5Z.HistLocal
